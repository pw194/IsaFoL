-- | Unverified SMT-LIB 2.6 front end for the verified DPLL(T) MIA solvers.
--
-- Supported fragment: quantifier-free linear integer/real arithmetic with
-- Boolean constants (QF_LIA, QF_LRA, QF_LIRA, QF_IDL, QF_RDL and their
-- Reals_Ints extensions), i.e. everything @Mia_formula Nat@ can express.
--
-- What happens here (and is therefore trusted):
--
--   * linear terms are normalised to  @sum c_i * x_i  REL  c@;
--   * Boolean connectives (=>, xor, Boolean =, distinct, ite, let,
--     define-fun, :named) are expanded into and/or/not, and negations are
--     pushed to the literals (Mia_formula has no Not; the polarity flag of
--     'Lit' / 'BVar' is left to the verified side);
--   * the non-linear-looking but definable operations get /definitional/
--     auxiliary variables, which never occur in models that are printed:
--
--       > (ite c a b)  ~>  t   with  (c => t = a) and (not c => t = b)
--       > (abs a)      ~>  (ite (>= a 0) a (- a))
--       > (div a k)    ~>  q   with  a = k*q + r,  0 <= r <= |k| - 1   (q, r Int)
--       > (mod a k)    ~>  r   (same q, r; k a non-zero integer constant)
--       > (to_int a)   ~>  n   with  n <= a < n + 1                    (n Int)
--       > (is_int a)   ~>  (= a (to_int a))
--
--     Each of these constraints has exactly one solution for the auxiliary
--     variable, so asserting it globally is sound and complete, and the
--     auxiliaries are added to the list of integer variables where required.
--
-- To keep the trusted part honest, every model reported by the solver can be
-- checked against the assertions /as written/ with an independent evaluator
-- ('checkModel'); this does not use the elaboration above at all.
module SMTLib
  ( -- * What is handed to the verified solver
    Sort(..), Rel(..), Formula(..), Problem(..), Model(..)
    -- * Reading scripts
  , SExpr(..), parseSExprs
    -- * Executing commands
  , St, emptySt, Cmd(..), command
    -- * Models
  , checkModel, showModel, getValue
    -- * Debugging
  , dumpProblem
  ) where

import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Data.Char (isAlphaNum, isDigit, isSpace)
import Data.List (intercalate)
import Data.Ratio (denominator, numerator)
import Control.Monad (ap, foldM, forM, forM_, unless, when, zipWithM)

------------------------------------------------------------------------------
-- Output types

data Sort = SInt | SReal | SBool deriving (Eq, Show)

data Rel = RLt | RGt | RLe | RGe | REq deriving (Eq, Ord, Show)

-- | Mirror of @Mia_formula Nat@:
--
--   * @FConj@ ~ @Conj@, @FDisj@ ~ @Disj@,
--   * @FLit pol rel [(x_i, c_i)] c@ ~ @Lit pol (rel (lp_of_list [(x_i, c_i)]) c)@,
--   * @FBVar pol b@ ~ @BVar pol b@.
--
-- Variables of a literal are distinct and have non-zero coefficients.
data Formula
  = FConj [Formula]
  | FDisj [Formula]
  | FLit Bool Rel [(Int, Rational)] Rational
  | FBVar Bool Int
  deriving Show

data Problem = Problem
  { pFormula :: Formula               -- ^ all assertions (and assumptions)
  , pIntVars :: [Int]                 -- ^ arithmetic variables of sort Int,
                                      --   auxiliaries included
  , pVars    :: [(String, Sort, Int)] -- ^ declared constants in order: Int/Real
                                      --   index the arithmetic valuation,
                                      --   Bool the Boolean one
  , pChecks  :: [SExpr]               -- ^ assertions and assumptions as written
  , pStatus  :: Maybe String          -- ^ value of the last @(set-info :status _)@
  }

-- | A model as returned by the solver.
data Model = Model { mArith :: Int -> Rational, mBool :: Int -> Bool }

------------------------------------------------------------------------------
-- S-expressions

data SExpr = SSym String | SStr String | SList [SExpr]

instance Show SExpr where
  show (SSym s)  = showSymbol s
  show (SStr s)  = "\"" ++ concatMap (\c -> if c == '"' then "\"\"" else [c]) s ++ "\""
  show (SList l) = "(" ++ unwords (map show l) ++ ")"

showSymbol :: String -> String
showSymbol s
  | simple = s
  | otherwise = "|" ++ s ++ "|"
  where
    simple = not (null s) && all ok s && (not (any isDigit (take 1 s)) || all isDigit s || isDecimal s)
    ok c = isAlphaNum c || c `elem` "~!@$%^&*_-+=<>.?/:#"
    isDecimal x = case parseNum x of Just _ -> True; Nothing -> False

-- | Parse a whole script lazily: returns the well-formed prefix of top-level
-- S-expressions and, if the input is malformed after that prefix, an error.
-- Commands before a syntax error are therefore still executed.
parseSExprs :: String -> ([SExpr], Maybe String)
parseSExprs src = case skip src of
  [] -> ([], Nothing)
  s  -> case sexpr s of
    Left err     -> ([], Just err)
    Right (e, r) -> let (es, err) = parseSExprs r in (e : es, err)

skip :: String -> String
skip (c : cs)
  | isSpace c = skip cs
  | c == ';'  = skip (dropWhile (/= '\n') cs)
skip s = s

sexpr :: String -> Either String (SExpr, String)
sexpr ('(' : r) = list (skip r) []
  where
    list (')' : r') acc = Right (SList (reverse acc), r')
    list [] _ = Left "missing ')'"
    list s acc = do (e, r') <- sexpr s; list (skip r') (e : acc)
sexpr (')' : _) = Left "unexpected ')'"
sexpr ('|' : r) = case break (== '|') r of
  (s, _ : r') -> Right (SSym s, r')
  _           -> Left "unterminated quoted symbol"
sexpr ('"' : r) = str r ""
  where
    str ('"' : '"' : r') acc = str r' ('"' : acc)
    str ('"' : r') acc       = Right (SStr (reverse acc), r')
    str (x : r') acc         = str r' (x : acc)
    str [] _                 = Left "unterminated string literal"
sexpr s = case break (\x -> isSpace x || x `elem` "();|\"") s of
  ([], _) -> Left "unexpected end of input"
  (a, r)  -> Right (SSym a, r)

------------------------------------------------------------------------------
-- Internal representation

-- | Linear term: coefficients of arithmetic variables plus a constant.
-- Invariant: no zero coefficients.
type Lin = (M.Map Int Rational, Rational)

-- | Boolean structure over linear atoms. @BAtom r t@ means @t r 0@.
data BF = BConst Bool | BAtom Rel Lin | BV Int | BNot BF | BAnd [BF] | BOr [BF]

-- | Value of an elaborated term. The sort of an arithmetic value is kept so
-- that integrality is known: a @VA SInt@ term has integer coefficients over
-- Int variables and an integer constant.
data Val = VB BF | VA Sort Lin

-- | User-defined function (define-fun, or a :named term).
data Fun = Fun [(String, Sort)] Sort SExpr

-- | Everything that is subject to push/pop.
data Scope = Scope
  { scDecls   :: M.Map String (Sort, Int)
  , scOrder   :: [(String, Sort, Int)]           -- ^ reversed
  , scFuns    :: M.Map String Fun
  , scConsts  :: M.Map String Val                -- ^ elaborated 0-ary definitions
  , scIntVars :: [Int]                           -- ^ declared and auxiliary Int vars
  , scAsserts :: [BF]                            -- ^ reversed, side conditions included
  , scSource  :: [SExpr]                         -- ^ reversed, as written
  , scDivMod  :: M.Map (Lin, Rational) (Int, Int) -- ^ (a, k) |-> (q, r)
  , scToInt   :: M.Map Lin Int
  }

emptyScope :: Scope
emptyScope = Scope M.empty [] M.empty M.empty [] [] [] M.empty M.empty

-- | Interpreter state. Variable counters only grow, so indices are never
-- reused after a pop.
data St = St
  { stCur    :: Scope
  , stStack  :: [Scope]   -- ^ saved scopes, most recent push first
  , stNArith :: Int
  , stNBool  :: Int
  , stStatus :: Maybe String
  }

emptySt :: St
emptySt = St emptyScope [] 0 0 Nothing

------------------------------------------------------------------------------
-- A small state + error monad for elaboration (no dependency on mtl)

newtype E a = E { runE :: St -> Either String (a, St) }

instance Functor E where
  fmap f (E g) = E $ \s -> fmap (\(a, s') -> (f a, s')) (g s)

instance Applicative E where
  pure a = E $ \s -> Right (a, s)
  (<*>) = ap

instance Monad E where
  E g >>= k = E $ \s -> g s >>= \(a, s') -> runE (k a) s'

failE :: String -> E a
failE msg = E $ \_ -> Left msg

liftE :: Either String a -> E a
liftE = either failE pure

getCur :: E Scope
getCur = E $ \s -> Right (stCur s, s)

modifyCur :: (Scope -> Scope) -> E ()
modifyCur f = E $ \s -> Right ((), s { stCur = f (stCur s) })

freshArith :: Sort -> E Int
freshArith srt = E $ \s ->
  let i = stNArith s
      c = stCur s
      c' = if srt == SInt then c { scIntVars = i : scIntVars c } else c
  in Right (i, s { stNArith = i + 1, stCur = c' })

freshBool :: E Int
freshBool = E $ \s -> Right (stNBool s, s { stNBool = stNBool s + 1 })

-- | Add a definitional side condition for an auxiliary variable.
side :: BF -> E ()
side b = modifyCur $ \c -> c { scAsserts = b : scAsserts c }

------------------------------------------------------------------------------
-- Smart constructors (only constant folding and flattening)

bnot :: BF -> BF
bnot (BConst b) = BConst (not b)
bnot (BNot a)   = a
bnot a          = BNot a

band :: [BF] -> BF
band xs
  | any isFalse ys = BConst False
  | null ys        = BConst True
  | [y] <- ys      = y
  | otherwise      = BAnd ys
  where
    ys = filter (not . isTrue) (concatMap flat xs)
    flat (BAnd zs) = concatMap flat zs
    flat z = [z]

bor :: [BF] -> BF
bor xs
  | any isTrue ys = BConst True
  | null ys       = BConst False
  | [y] <- ys     = y
  | otherwise     = BOr ys
  where
    ys = filter (not . isFalse) (concatMap flat xs)
    flat (BOr zs) = concatMap flat zs
    flat z = [z]

isTrue, isFalse :: BF -> Bool
isTrue (BConst True) = True
isTrue _ = False
isFalse (BConst False) = True
isFalse _ = False

-- | Written as conjunctions of clauses, which suits the (exponential)
-- distribution-based CNF conversion on the verified side for top-level
-- (positive) occurrences.
iffB, xorB :: BF -> BF -> BF
iffB a b = band [bor [bnot a, b], bor [a, bnot b]]
xorB a b = band [bor [a, b], bor [bnot a, bnot b]]

iteB :: BF -> BF -> BF -> BF
iteB c a b = band [bor [bnot c, a], bor [c, b]]

atom :: Rel -> Lin -> BF
atom r (m, c)
  | M.null m  = BConst (holds r c)
  | otherwise = BAtom r (m, c)
  where
    holds RLt x = x < 0
    holds RGt x = x > 0
    holds RLe x = x <= 0
    holds RGe x = x >= 0
    holds REq x = x == 0

cmp :: Rel -> Lin -> Lin -> BF
cmp r a b = atom r (sub a b)

constL :: Rational -> Lin
constL q = (M.empty, q)

varL :: Int -> Lin
varL i = (M.singleton i 1, 0)

add, sub :: Lin -> Lin -> Lin
add (m1, c1) (m2, c2) = (M.filter (/= 0) (M.unionWith (+) m1 m2), c1 + c2)
sub a b = add a (scale (-1) b)

scale :: Rational -> Lin -> Lin
scale 0 _ = constL 0
scale k (m, c) = (M.map (k *) m, k * c)

isConst :: Lin -> Maybe Rational
isConst (m, c) = if M.null m then Just c else Nothing

------------------------------------------------------------------------------
-- Elaboration of terms

parseSort :: SExpr -> Either String Sort
parseSort (SSym "Int")  = Right SInt
parseSort (SSym "Real") = Right SReal
parseSort (SSym "Bool") = Right SBool
parseSort s = Left ("unsupported sort: " ++ show s)

parseNum :: String -> Maybe (Sort, Rational)
parseNum s = case break (== '.') s of
  (a, "") | digits a -> Just (SInt, fromInteger (read a))
  (a, _ : b) | digits a, digits b ->
    Just (SReal, fromInteger (read (a ++ b)) / fromInteger (10 ^ length b))
  _ -> Nothing
  where digits x = not (null x) && all isDigit x

sortOfVal :: Val -> Sort
sortOfVal (VB _)   = SBool
sortOfVal (VA s _) = s

-- | Coerce a value to a declared sort (Int may be used where Real is
-- expected, as most solvers allow).
coerce :: String -> Sort -> Val -> E Val
coerce _ SBool v@(VB _) = pure v
coerce _ SReal (VA _ l) = pure (VA SReal l)
coerce _ SInt v@(VA SInt _) = pure v
coerce what s v = failE ("ill-sorted " ++ what ++ ": expected " ++ show s ++
                         ", got " ++ show (sortOfVal v))

varVal :: Sort -> Int -> Val
varVal SBool i = VB (BV i)
varVal s i     = VA s (varL i)

elab :: M.Map String Val -> SExpr -> E Val
elab env (SSym s)
  | Just v <- M.lookup s env = pure v
  | s == "true"  = pure (VB (BConst True))
  | s == "false" = pure (VB (BConst False))
  | otherwise = do
      cur <- getCur
      case () of
        _ | Just (srt, i) <- M.lookup s (scDecls cur) -> pure (varVal srt i)
          | Just v <- M.lookup s (scConsts cur) -> pure v
          | Just _ <- M.lookup s (scFuns cur) ->
              failE ("function " ++ s ++ " used without arguments")
          | Just (srt, r) <- parseNum s -> pure (VA srt (constL r))
          | otherwise -> failE ("unknown symbol: " ++ showSymbol s)
elab _ (SStr _) = failE "string literals are not supported"
elab env (SList [SSym "let", SList binds, body]) = do
  bs <- forM binds $ \b -> case b of
    SList [SSym x, e] -> (,) x <$> elab env e
    _ -> failE ("malformed let binding: " ++ show b)
  elab (M.union (M.fromList bs) env) body          -- parallel let
elab env (SList (SSym "!" : e : attrs)) = do
  v <- elab env e
  forM_ (named attrs) $ \n -> do
    unless (M.null env) $
      failE ("named term " ++ showSymbol n ++ " must not contain let-bound variables")
    checkFresh n
    modifyCur $ \c -> c { scFuns   = M.insert n (Fun [] (sortOfVal v) e) (scFuns c)
                        , scConsts = M.insert n v (scConsts c) }
  pure v
elab _ (SList (SSym q : _))
  | q `elem` ["forall", "exists"] = failE "quantifiers are not supported"
  | q `elem` ["_", "as", "match"] = failE (q ++ " terms are not supported")
elab env (SList (SSym f : args)) = do
  vs <- mapM (elab env) args
  cur <- getCur
  case M.lookup f (scFuns cur) of
    Just (Fun ps _ _) | null ps -> failE ("constant " ++ showSymbol f ++ " applied to arguments")
    Just (Fun ps srt body) -> do
      unless (length ps == length vs) $
        failE ("wrong number of arguments for " ++ showSymbol f)
      vs' <- zipWithM (\(x, s) v -> coerce ("argument " ++ x ++ " of " ++ f) s v) ps vs
      elab (M.fromList (zip (map fst ps) vs')) body >>= coerce ("result of " ++ f) srt
    Nothing -> builtin f vs
elab _ e = failE ("unsupported term: " ++ show e)

named :: [SExpr] -> [String]
named (SSym ":named" : SSym n : r) = n : named r
named (_ : r) = named r
named [] = []

builtin :: String -> [Val] -> E Val
builtin f vs = case f of
  "not" -> case vs of [VB a] -> bool (bnot a); _ -> bad
  "and" -> bools >>= bool . band
  "or"  -> bools >>= bool . bor
  "=>"  -> do bs <- bools; atLeast 2; bool (foldr1 (\a b -> bor [bnot a, b]) bs)
  "xor" -> do bs <- bools; atLeast 2; bool (foldl1 xorB bs)
  "ite" -> case vs of
    [VB c, VB a, VB b]       -> bool (iteB c a b)
    [VB c, VA s1 a, VA s2 b] -> let s = joinS [s1, s2] in VA s <$> iteA s c a b
    _ -> bad
  "=" | all isB vs -> do bs <- bools; atLeast 2; bool (band (chain iffB bs))
      | otherwise  -> do as <- ariths; atLeast 2; bool (band (chain (cmp REq) as))
  "distinct"
      | all isB vs -> do bs <- bools; atLeast 2; bool (band (pairs xorB bs))
      | otherwise  -> do as <- ariths; atLeast 2
                         bool (band (pairs (\a b -> bnot (cmp REq a b)) as))
  "<"  -> rel RLt
  "<=" -> rel RLe
  ">"  -> rel RGt
  ">=" -> rel RGe
  "+"  -> do as <- ariths; atLeast 1; arith (foldl1 add as)
  "-"  -> do as <- ariths
             case as of
               [a]      -> arith (scale (-1) a)
               (a : bs) -> arith (foldl sub a bs)
               []       -> bad
  "*"  -> do as <- ariths
             case as of
               (a : rest) -> foldM mul a rest >>= arith
               []         -> bad
  "/"  -> do as <- ariths
             (a0, ds) <- case as of
               (a0 : ds@(_ : _)) -> pure (a0, ds)
               _ -> bad
             ks <- forM ds $ \a -> case isConst a of
               Nothing -> failE "division by a non-constant term is not supported"
               Just 0  -> failE "division by zero is not supported"
               Just k  -> pure k
             pure (VA SReal (scale (1 / product ks) a0))
  "div" -> do as <- intArgs
              case as of
                (a0 : ds@(_ : _)) -> VA SInt <$> foldM (\a b -> fst <$> divMod' a b) a0 ds
                _ -> bad
  "mod" -> case vs of
    [_, _] -> do as <- intArgs
                 case as of
                   [a, b] -> VA SInt . snd <$> divMod' a b
                   _ -> bad
    _ -> bad
  "abs" -> case vs of
    [VA s a] -> VA s <$> iteA s (atom RGe a) a (scale (-1) a)
    _ -> bad
  "to_real" -> case vs of [VA _ l] -> pure (VA SReal l); _ -> bad
  "to_int" -> case vs of
    [VA SInt l] -> pure (VA SInt l)
    [VA _ l]    -> VA SInt <$> toInt l
    _ -> bad
  "is_int" -> case vs of
    [VA SInt _] -> bool (BConst True)
    [VA _ l]    -> do n <- toInt l; bool (cmp REq l n)
    _ -> bad
  _ -> failE ("unknown or unsupported function: " ++ showSymbol f)
  where
    bad = failE ("ill-sorted application of " ++ f)
    atLeast n = when (length vs < n) bad
    isB (VB _) = True
    isB _      = False
    bools  = forM vs $ \v -> case v of VB b -> pure b; _ -> bad
    ariths = forM vs $ \v -> case v of VA _ l -> pure l; _ -> bad
    intArgs = forM vs $ \v -> case v of
      VA SInt l -> pure l
      _ -> failE (f ++ " expects Int arguments")
    srt = joinS [s | VA s _ <- vs]
    bool = pure . VB
    arith = pure . VA srt
    rel r = do as <- ariths; atLeast 2; bool (band (chain (cmp r) as))
    chain g xs = zipWith g xs (drop 1 xs)
    pairs g xs = [g a b | (i, a) <- zip [0 :: Int ..] xs, (j, b) <- zip [0 ..] xs, i < j]
    mul a b
      | Just k <- isConst a = pure (scale k b)
      | Just k <- isConst b = pure (scale k a)
      | otherwise = failE "non-linear multiplication is not supported"

joinS :: [Sort] -> Sort
joinS ss = if SReal `elem` ss then SReal else SInt

-- | Numeric if-then-else via an auxiliary variable @t@ with
-- @(c => t = a) /\ (not c => t = b)@.
iteA :: Sort -> BF -> Lin -> Lin -> E Lin
iteA _ (BConst True) a _ = pure a
iteA _ (BConst False) _ b = pure b
iteA s c a b
  | a == b = pure a
  | otherwise = do
      t <- freshArith s
      side (iteB c (cmp REq (varL t) a) (cmp REq (varL t) b))
      pure (varL t)

-- | SMT-LIB (Euclidean) division by a non-zero integer constant @k@:
-- @a = k*q + r@ and @0 <= r <= |k| - 1@ with Int auxiliaries @q@, @r@.
divMod' :: Lin -> Lin -> E (Lin, Lin)
divMod' a b = case isConst b of
  Nothing -> failE "div/mod by a non-constant term is not supported"
  Just 0  -> failE "div/mod by zero is not supported"
  Just k | denominator k /= 1 -> failE "div/mod by a non-integer"
         | Just x <- isConst a -> let (q, r) = euclid (numerator x) (numerator k)
                                  in pure (constL (fromInteger q), constL (fromInteger r))
         | otherwise -> do
             cur <- getCur
             case M.lookup (a, k) (scDivMod cur) of
               Just (q, r) -> pure (varL q, varL r)
               Nothing -> do
                 q <- freshArith SInt
                 r <- freshArith SInt
                 side (band [ cmp REq a (add (scale k (varL q)) (varL r))
                            , atom RGe (varL r)
                            , cmp RLe (varL r) (constL (abs k - 1)) ])
                 modifyCur $ \c -> c { scDivMod = M.insert (a, k) (q, r) (scDivMod c) }
                 pure (varL q, varL r)

euclid :: Integer -> Integer -> (Integer, Integer)
euclid m n = (signum n * (m `div` abs n), m `mod` abs n)

-- | Floor via an Int auxiliary @n@ with @n <= a < n + 1@.
toInt :: Lin -> E Lin
toInt a
  | Just x <- isConst a = pure (constL (fromInteger (floor x)))
  | otherwise = do
      cur <- getCur
      case M.lookup a (scToInt cur) of
        Just n -> pure (varL n)
        Nothing -> do
          n <- freshArith SInt
          side (band [cmp RLe (varL n) a, cmp RLt a (add (varL n) (constL 1))])
          modifyCur $ \c -> c { scToInt = M.insert a n (scToInt c) }
          pure (varL n)

-- | Push negations to the literals and build the 'Formula'.
toFormula :: Bool -> BF -> Formula
toFormula pol (BConst b) = if b == pol then FConj [] else FDisj []
toFormula pol (BV i)     = FBVar pol i
toFormula pol (BNot a)   = toFormula (not pol) a
toFormula pol (BAnd xs)  = (if pol then FConj else FDisj) (map (toFormula pol) xs)
toFormula pol (BOr xs)   = (if pol then FDisj else FConj) (map (toFormula pol) xs)
toFormula pol (BAtom r (m, c)) = FLit pol r (M.toList m) (negate c)

------------------------------------------------------------------------------
-- Commands

data Cmd
  = Silent              -- ^ nothing to print, a previous model stays valid
  | Changed             -- ^ the assertion stack changed: invalidates a model
  | Echo String
  | Reply String        -- ^ answer to get-info
  | CheckSat Problem
  | GetModel
  | GetValue [SExpr]
  | Exit

supportedLogics :: [String]
supportedLogics = ["QF_LIA", "QF_LRA", "QF_LIRA", "QF_IDL", "QF_RDL", "QF_SAT", "ALL"]

-- | Execute one command. On @Left@ the state is unchanged (commands are atomic).
command :: St -> SExpr -> Either String (St, Cmd)
command st e = case e of
  SList [SSym "set-logic", SSym l]
    | l `elem` supportedLogics -> ok st Silent
    | otherwise -> Left ("unsupported logic: " ++ l)
  SList (SSym "set-info" : SSym ":status" : SSym s : _) -> ok st { stStatus = Just s } Silent
  SList (SSym "set-info" : _)   -> ok st Silent
  SList (SSym "set-option" : _) -> ok st Silent
  SList [SSym "get-info", SSym k] -> ok st (Reply (info k))
  SList [SSym "declare-const", SSym x, s]          -> run (declare x s) (const Changed)
  SList [SSym "declare-fun", SSym x, SList [], s]  -> run (declare x s) (const Changed)
  SList [SSym "declare-fun", _, SList _, _] -> Left "uninterpreted functions are not supported"
  SList [SSym "define-fun", SSym f, SList ps, s, body] -> run (defineFun f ps s body) (const Changed)
  SList [SSym "assert", t] -> run (assertTerm t) (const Changed)
  SList [SSym "check-sat"] -> run (problem []) CheckSat
  SList [SSym "check-sat-assuming", SList as] -> run (problem as) CheckSat
  SList [SSym "get-model"] -> ok st GetModel
  SList [SSym "get-value", SList ts] | not (null ts) -> ok st (GetValue ts)
  SList [SSym "push"] -> push 1
  SList [SSym "push", SSym n] | all isDigit n, not (null n) -> push (read n)
  SList [SSym "pop"] -> pop 1
  SList [SSym "pop", SSym n] | all isDigit n, not (null n) -> pop (read n)
  SList [SSym "reset"] -> ok emptySt Changed
  SList [SSym "reset-assertions"] -> ok st { stCur = emptyScope, stStack = [] } Changed
  SList [SSym "echo", SStr s] -> ok st (Echo s)
  SList [SSym "exit"] -> ok st Exit
  SList (SSym c : _)
    | c `elem` [ "declare-sort", "define-sort", "declare-datatype", "declare-datatypes"
               , "define-fun-rec", "define-funs-rec", "get-unsat-core", "get-proof"
               , "get-unsat-assumptions", "get-assignment", "get-assertions" ]
    -> Left (c ++ " is not supported")
    | otherwise -> Left ("unknown or malformed command: " ++ show e)
  _ -> Left ("malformed command: " ++ show e)
  where
    ok s c = Right (s, c)
    run :: E a -> (a -> Cmd) -> Either String (St, Cmd)
    run m k = do (a, s) <- runE m st; pure (s, k a)
    push n = ok st { stStack = replicate n (stCur st) ++ stStack st } Changed
    pop 0 = ok st Changed
    pop n | n <= length (stStack st) =
              let (dropped, rest) = splitAt n (stStack st)
              in ok st { stCur = last dropped, stStack = rest } Changed
          | otherwise = Left "pop: not enough assertion levels"
    info ":name"    = "(:name \"mia\")"
    info ":version" = "(:version \"0.1\")"
    info ":authors" = "(:authors \"verified DPLL(T) + MIA, Isabelle/HOL code export\")"
    info ":error-behavior" = "(:error-behavior immediate-exit)"
    info _ = "unsupported"

checkFresh :: String -> E ()
checkFresh x = do
  cur <- getCur
  when (x `elem` ["true", "false"] || M.member x (scDecls cur) || M.member x (scFuns cur)) $
    failE ("symbol already declared: " ++ showSymbol x)

declare :: String -> SExpr -> E ()
declare x s = do
  checkFresh x
  srt <- liftE (parseSort s)
  i <- if srt == SBool then freshBool else freshArith srt
  modifyCur $ \c -> c { scDecls = M.insert x (srt, i) (scDecls c)
                      , scOrder = (x, srt, i) : scOrder c }

defineFun :: String -> [SExpr] -> SExpr -> SExpr -> E ()
defineFun f ps s body = do
  checkFresh f
  when (f `S.member` symbolsOf body) $
    failE ("recursive definition of " ++ showSymbol f ++ " is not supported")
  ps' <- forM ps $ \p -> case p of
    SList [SSym x, s0] -> (,) x <$> liftE (parseSort s0)
    _ -> failE ("malformed parameter in define-fun " ++ showSymbol f)
  srt <- liftE (parseSort s)
  when (null ps') $ do            -- elaborate constants once (shares auxiliaries)
    v <- elab M.empty body >>= coerce ("body of " ++ f) srt
    modifyCur $ \c -> c { scConsts = M.insert f v (scConsts c) }
  modifyCur $ \c -> c { scFuns = M.insert f (Fun ps' srt body) (scFuns c) }

symbolsOf :: SExpr -> S.Set String
symbolsOf (SSym s)  = S.singleton s
symbolsOf (SStr _)  = S.empty
symbolsOf (SList l) = S.unions (map symbolsOf l)

assertTerm :: SExpr -> E ()
assertTerm t = do
  v <- elab M.empty t
  case v of
    VB b -> modifyCur $ \c -> c { scAsserts = b : scAsserts c, scSource = t : scSource c }
    _    -> failE "assert of a non-Boolean term"

problem :: [SExpr] -> E Problem
problem assumptions = do
  extra <- forM assumptions $ \a -> do
    v <- elab M.empty a
    case v of
      VB b -> pure b
      _    -> failE ("non-Boolean assumption: " ++ show a)
  E $ \st ->
    let cur = stCur st
    in Right (Problem
         { pFormula = toFormula True (band (reverse (scAsserts cur) ++ extra))
         , pIntVars = reverse (scIntVars cur)
         , pVars    = reverse (scOrder cur)
         , pChecks  = reverse (scSource cur) ++ assumptions
         , pStatus  = stStatus st
         }, st)

------------------------------------------------------------------------------
-- Independent evaluator (used for checking models and for get-value).
-- It works on the terms as written and shares nothing with 'elab' except
-- the lookup of declared symbols.

data EV = EB Bool | EN Rational

evalT :: St -> Model -> M.Map String EV -> SExpr -> Either String EV
evalT st m env (SSym s)
  | Just v <- M.lookup s env = Right v
  | s == "true"  = Right (EB True)
  | s == "false" = Right (EB False)
  | Just (srt, i) <- M.lookup s (scDecls cur) =
      Right (if srt == SBool then EB (mBool m i) else EN (mArith m i))
  | Just (Fun [] _ body) <- M.lookup s (scFuns cur) = evalT st m M.empty body
  | Just (_, r) <- parseNum s = Right (EN r)
  | otherwise = Left ("unknown symbol: " ++ showSymbol s)
  where cur = stCur st
evalT st m env (SList [SSym "let", SList binds, body]) = do
  bs <- forM binds $ \b -> case b of
    SList [SSym x, e] -> (,) x <$> evalT st m env e
    _ -> Left ("malformed let binding: " ++ show b)
  evalT st m (M.union (M.fromList bs) env) body
evalT st m env (SList (SSym "!" : e : _)) = evalT st m env e
evalT st m env (SList (SSym f : args)) = do
  vs <- mapM (evalT st m env) args
  case M.lookup f (scFuns (stCur st)) of
    Just (Fun ps _ body) | not (null ps) ->
      evalT st m (M.fromList (zip (map fst ps) vs)) body
    _ -> evalBuiltin f vs
evalT _ _ _ e = Left ("cannot evaluate " ++ show e)

evalBuiltin :: String -> [EV] -> Either String EV
evalBuiltin f vs = case (f, vs) of
  ("not", [EB a])  -> b (not a)
  ("and", _)       -> b . and =<< bs
  ("or", _)        -> b . or =<< bs
  ("=>", _)        -> do xs <- bs; b (foldr1 (\x y -> not x || y) xs)
  ("xor", _)       -> do xs <- bs; b (foldl1 (/=) xs)
  ("ite", [EB c, x, y]) -> Right (if c then x else y)
  ("=", EB _ : _)  -> do xs <- bs; b (and (zipWith (==) xs (drop 1 xs)))
  ("=", _)         -> do xs <- ns; b (and (zipWith (==) xs (drop 1 xs)))
  ("distinct", EB _ : _) -> do xs <- bs; b (allPairs (/=) xs)
  ("distinct", _)  -> do xs <- ns; b (allPairs (/=) xs)
  ("<", _)         -> chainN (<)
  ("<=", _)        -> chainN (<=)
  (">", _)         -> chainN (>)
  (">=", _)        -> chainN (>=)
  ("+", _)         -> n . sum =<< ns
  ("-", [EN x])    -> n (negate x)
  ("-", _)         -> do xs <- ns; n (foldl1 (-) xs)
  ("*", _)         -> n . product =<< ns
  ("/", _)         -> do xs <- ns
                         when (any (== 0) (drop 1 xs)) $ Left "division by zero"
                         n (foldl1 (/) xs)
  ("div", _)       -> do xs <- ints
                         case xs of
                           (x0 : ys) -> do q <- foldM (\x y -> fst <$> eu x y) x0 ys; n (fromInteger q)
                           [] -> Left "div expects arguments"
  ("mod", [_, _])  -> do xs <- ints
                         case xs of
                           [x, y] -> do (_, r) <- eu x y; n (fromInteger r)
                           _ -> Left "mod expects two arguments"
  ("abs", [EN x])  -> n (abs x)
  ("to_real", [EN x]) -> n x
  ("to_int", [EN x])  -> n (fromInteger (floor x))
  ("is_int", [EN x])  -> b (denominator x == 1)
  _ -> Left ("cannot evaluate application of " ++ showSymbol f)
  where
    b = Right . EB
    n = Right . EN
    bs = do xs <- forM vs $ \v -> case v of EB x -> Right x; _ -> Left ("ill-sorted " ++ f)
            when (null xs && f `elem` ["=>", "xor", "=", "distinct"]) $ Left ("no arguments for " ++ f)
            pure xs
    ns = do xs <- forM vs $ \v -> case v of EN x -> Right x; _ -> Left ("ill-sorted " ++ f)
            when (null xs) $ Left ("no arguments for " ++ f)
            pure xs
    ints = do xs <- ns
              unless (all ((== 1) . denominator) xs) $ Left (f ++ " of a non-integer")
              when (length xs < 2) $ Left ("too few arguments for " ++ f)
              pure (map numerator xs)
    eu x y | y == 0 = Left "div/mod by zero"
           | otherwise = Right (euclid x y)
    chainN r = do xs <- ns; b (and (zipWith r xs (drop 1 xs)))
    allPairs r xs = and [r x y | (i, x) <- zip [0 :: Int ..] xs, (j, y) <- zip [0 ..] xs, i < j]

-- | Check a model against the assertions and assumptions as written, and the
-- integrality of all declared Int constants.
checkModel :: St -> Problem -> Model -> Either String ()
checkModel st p m = do
  forM_ (pVars p) $ \(x, s, i) ->
    when (s == SInt && denominator (mArith m i) /= 1) $
      Left ("the value of the Int constant " ++ showSymbol x ++ " is not an integer")
  forM_ (pChecks p) $ \t -> case evalT st m M.empty t of
    Right (EB True) -> Right ()
    Right _  -> Left ("assertion is false in the model: " ++ abbrev (show t))
    Left err -> Left ("could not evaluate " ++ abbrev (show t) ++ ": " ++ err)
  where abbrev s = if length s > 300 then take 300 s ++ " ..." else s

-- | Answer to @(get-model)@: the declared constants only.
showModel :: Problem -> Model -> String
showModel p m = unlines $ ["("] ++ map def (pVars p) ++ [")"]
  where
    def (x, s, i) = "  (define-fun " ++ showSymbol x ++ " () " ++ sortName s ++ " " ++ value s i ++ ")"
    value SBool i = if mBool m i then "true" else "false"
    value s i     = showNum s (mArith m i)

sortName :: Sort -> String
sortName SInt  = "Int"
sortName SReal = "Real"
sortName SBool = "Bool"

-- | SMT-LIB literal for a number: Int as @5@ / @(- 5)@, Real as @2.0@ /
-- @(/ 1.0 3.0)@ / @(- (/ 1.0 3.0))@.
showNum :: Sort -> Rational -> String
showNum s q = if q < 0 then "(- " ++ pos (negate q) ++ ")" else pos q
  where
    pos x
      | s == SInt, denominator x == 1 = show (numerator x)
      | denominator x == 1 = show (numerator x) ++ ".0"
      | otherwise = "(/ " ++ show (numerator x) ++ ".0 " ++ show (denominator x) ++ ".0)"

-- | Answer to @(get-value (t1 ... tn))@.
getValue :: St -> Model -> [SExpr] -> Either String String
getValue st m ts = do
  rs <- forM ts $ \t -> do
    v <- evalT st m M.empty t
    let s = either (const Nothing) (Just . sortOfVal . fst) (runE (elab M.empty t) st)
    pure ("(" ++ show t ++ " " ++ render s v ++ ")")
  pure ("(" ++ intercalate "\n " rs ++ ")")
  where
    render _ (EB x) = if x then "true" else "false"
    render (Just SReal) (EN x) = showNum SReal x
    render _ (EN x) = showNum (if denominator x == 1 then SInt else SReal) x

------------------------------------------------------------------------------
-- Debugging: the problem handed to the solver, as an SMT-LIB script.
-- Arithmetic variable i is printed as x!i, Boolean variable i as p!i.

dumpProblem :: Problem -> String
dumpProblem p = unlines $
  [ "; formula handed to dpll_mia", "(set-logic QF_LIRA)" ] ++
  [ "; " ++ v ++ " is " ++ showSymbol x | (x, s, i) <- pVars p
                                       , let v = if s == SBool then pv i else xv i ] ++
  [ "(declare-const " ++ xv i ++ " " ++ (if S.member i ints then "Int" else "Real") ++ ")"
  | i <- S.toList avars ] ++
  [ "(declare-const " ++ pv i ++ " Bool)" | i <- S.toList bvars ] ++
  [ "(assert " ++ go (pFormula p) ++ ")", "(check-sat)" ]
  where
    ints  = S.fromList (pIntVars p)
    avars = S.unions [ ints, S.fromList [i | (_, s, i) <- pVars p, s /= SBool], fa (pFormula p) ]
    bvars = S.union (S.fromList [i | (_, SBool, i) <- pVars p]) (fb (pFormula p))
    fa (FConj fs) = S.unions (map fa fs)
    fa (FDisj fs) = S.unions (map fa fs)
    fa (FLit _ _ ps _) = S.fromList (map fst ps)
    fa (FBVar _ _) = S.empty
    fb (FConj fs) = S.unions (map fb fs)
    fb (FDisj fs) = S.unions (map fb fs)
    fb (FBVar _ i) = S.singleton i
    fb _ = S.empty
    xv i = "x!" ++ show i
    pv i = "p!" ++ show i
    lit True s  = s
    lit False s = "(not " ++ s ++ ")"
    go (FConj [])  = "true"
    go (FConj [f]) = go f
    go (FConj fs)  = "(and " ++ unwords (map go fs) ++ ")"
    go (FDisj [])  = "false"
    go (FDisj [f]) = go f
    go (FDisj fs)  = "(or " ++ unwords (map go fs) ++ ")"
    go (FBVar pol i) = lit pol (pv i)
    go (FLit pol r ps k) = lit pol ("(" ++ relS r ++ " " ++ poly ps ++ " " ++ showNum SReal k ++ ")")
    relS RLt = "<"
    relS RGt = ">"
    relS RLe = "<="
    relS RGe = ">="
    relS REq = "="
    poly []  = "0.0"
    poly [t] = mono t
    poly ts  = "(+ " ++ unwords (map mono ts) ++ ")"
    mono (i, c) = "(* " ++ showNum SReal c ++ " " ++
                  (if S.member i ints then "(to_real " ++ xv i ++ ")" else xv i) ++ ")"
