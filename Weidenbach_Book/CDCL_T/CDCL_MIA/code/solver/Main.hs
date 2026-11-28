-- | Entry point: SMT-LIB2 script -> (unverified) SMTLib front end -> verified dpll_mia.
--
-- Usage:
--   ./mia [--alt] [--no-preprocess] [--dump] file.smt2
--
--   --alt            use MIA_Solver_Alt (CDCL_MIA_Implementation_Alt: mixed_cs_solver
--                    as theory check) instead of MIA_Solver (CDCL_MIA_Implementation:
--                    decide_mia_formula as theory check)
--   --no-preprocess  pass No_Preprocess instead of Preprocess_Eqs as solver config
--   --dump           do not solve; print, for every check-sat, the formula that would
--                    be handed to dpll_mia as an SMT-LIB script (try: ... | z3 -in)
--
-- Commands are executed one by one. An error in a command prints
-- (error "...") and stops (SMT-LIB's immediate-exit behaviour), except for
-- get-model / get-value, which only report the error. Every model is checked
-- against the assertions as written; a failed check is reported on stderr.
--
-- Build (from code/solver):
--   ghc -O2 -i../full_procedure:../constraint_only -outputdir build Main.hs -o mia
module Main (main) where

import Control.Monad (unless)
import Data.List (partition)
import Data.Ratio (denominator, numerator, (%))
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (BufferMode (LineBuffering), hPutStr, hPutStrLn, hSetBuffering, stderr, stdout)

import qualified MIA_Solver as Full
import qualified MIA_Solver_Alt as Alt
import SMTLib

------------------------------------------------------------------------------
-- Configuration

data SolverChoice = SolverFull | SolverAlt deriving Show

data Config = Config
  { cfgSolver        :: SolverChoice
  , cfgPreprocessEqs :: Bool   -- ^ True: Preprocess_Eqs, False: No_Preprocess
  , cfgDump          :: Bool
  } deriving Show

defaultConfig :: Config
defaultConfig = Config { cfgSolver = SolverFull, cfgPreprocessEqs = True, cfgDump = False }

------------------------------------------------------------------------------
-- Calling the verified solvers
--
-- Both exported modules define their own (identical) types, so the
-- translation is written once against this record of the exported constants.

data Backend f = Backend
  { bConj :: [f] -> f
  , bDisj :: [f] -> f
  , bBVar :: Bool -> Int -> f
  , bLit  :: Bool -> Rel -> [(Int, Rational)] -> Rational -> f
  , bRun  :: Bool -> [Int] -> f -> Maybe Model   -- ^ flag: preprocess equations
  }

full :: Backend (Full.Mia_formula Full.Nat)
full = Backend
  { bConj = Full.Conj
  , bDisj = Full.Disj
  , bBVar = \pol i -> Full.BVar pol (nat i)
  , bLit  = \pol r ps c -> Full.Lit pol (con r (Full.lp_of_list [(nat x, rat q) | (x, q) <- ps]) (rat c))
  , bRun  = \pre is f ->
      let cfg = if pre then Full.Preprocess_Eqs else Full.No_Preprocess
      in fmap (\(v, b) -> Model (fromRat . v . nat) (b . nat)) (Full.dpll_mia_export cfg (map nat is) f)
  }
  where
    nat = Full.nat_of_integer . toInteger
    rat q = Full.rat_of_integers (numerator q) (denominator q)
    fromRat q = let (n, d) = Full.integers_of_rat q in n % d
    con RLt = Full.LT
    con RGt = Full.GT
    con RLe = Full.LEQ
    con RGe = Full.GEQ
    con REq = Full.EQ

alt :: Backend (Alt.Mia_formula Alt.Nat)
alt = Backend
  { bConj = Alt.Conj
  , bDisj = Alt.Disj
  , bBVar = \pol i -> Alt.BVar pol (nat i)
  , bLit  = \pol r ps c -> Alt.Lit pol (con r (Alt.lp_of_list [(nat x, rat q) | (x, q) <- ps]) (rat c))
  , bRun  = \pre is f ->
      let cfg = if pre then Alt.Preprocess_Eqs else Alt.No_Preprocess
      in fmap (\(v, b) -> Model (fromRat . v . nat) (b . nat)) (Alt.dpll_mia_export cfg (map nat is) f)
  }
  where
    nat = Alt.nat_of_integer . toInteger
    rat q = Alt.rat_of_integers (numerator q) (denominator q)
    fromRat q = let (n, d) = Alt.integers_of_rat q in n % d
    con RLt = Alt.LT
    con RGt = Alt.GT
    con RLe = Alt.LEQ
    con RGe = Alt.GEQ
    con REq = Alt.EQ

translate :: Backend f -> Formula -> f
translate b (FConj fs)       = bConj b (map (translate b) fs)
translate b (FDisj fs)       = bDisj b (map (translate b) fs)
translate b (FBVar pol i)    = bBVar b pol i
translate b (FLit pol r ps c) = bLit b pol r ps c

solveWith :: Backend f -> Config -> Problem -> Maybe Model
solveWith b cfg p = bRun b (cfgPreprocessEqs cfg) (pIntVars p) (translate b (pFormula p))

solve :: Config -> Problem -> Maybe Model
solve cfg = case cfgSolver cfg of
  SolverFull -> solveWith full cfg
  SolverAlt  -> solveWith alt cfg

------------------------------------------------------------------------------
-- Running scripts

data Result = NoResult | Unsat | Sat Problem Model

-- | Run an SMT-LIB2 script; returns False if an error occurred.
runScript :: Config -> String -> IO Bool
runScript cfg src = loop emptySt NoResult cmds
  where
    (cmds, syntaxErr) = parseSExprs src

    loop _ _ [] = maybe (return True) failWith syntaxErr
    loop st res (e : rest) = case command st e of
      Left err -> failWith err
      Right (st', c) -> case c of
        Silent  -> loop st' res rest
        Changed -> loop st' NoResult rest
        Echo s  -> putStrLn s >> loop st' res rest
        Reply s -> putStrLn s >> loop st' res rest
        Exit    -> return True
        CheckSat p
          | cfgDump cfg -> putStr (dumpProblem p) >> loop st' NoResult rest
          | otherwise -> do
              let r = solve cfg p
              putStrLn (maybe "unsat" (const "sat") r)
              checkStatus p (maybe "unsat" (const "sat") r)
              case r of
                Nothing -> loop st' Unsat rest
                Just m -> do
                  either (\err -> warn ("MODEL CHECK FAILED: " ++ err)) return (checkModel st' p m)
                  loop st' (Sat p m) rest
        GetModel -> do
          case res of
            Sat p m -> putStr (showModel p m)
            _ -> reportError "model is not available"
          loop st' res rest
        GetValue ts -> do
          case res of
            Sat _ m -> either reportError putStrLn (getValue st' m ts)
            _ -> reportError "model is not available"
          loop st' res rest

    failWith err = reportError err >> return False
    reportError err = putStrLn ("(error " ++ show err ++ ")")
    checkStatus p answer = case pStatus p of
      Just s | s `elem` ["sat", "unsat"], s /= answer ->
        warn ("expected " ++ s ++ " (set-info :status), but the answer is " ++ answer)
      _ -> return ()
    warn msg = hPutStrLn stderr ("; WARNING: " ++ msg)

------------------------------------------------------------------------------

usage :: String
usage = unlines
  [ "usage: mia [--alt] [--no-preprocess] [--dump] file.smt2"
  , ""
  , "  --alt            use MIA_Solver_Alt (mixed_cs_solver as theory check)"
  , "  --no-preprocess  use No_Preprocess instead of Preprocess_Eqs"
  , "  --dump           print the formula handed to dpll_mia for every check-sat"
  , "                   instead of solving" ]

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  args <- getArgs
  let (flags, files) = partition (\a -> take 2 a == "--") args
      flag c "--alt"           = Right c { cfgSolver = SolverAlt }
      flag c "--no-preprocess" = Right c { cfgPreprocessEqs = False }
      flag c "--dump"          = Right c { cfgDump = True }
      flag _ f                 = Left f
  case foldl (\c f -> c >>= (`flag` f)) (Right defaultConfig) flags of
    Left "--help" -> putStr usage
    Left f -> do
      hPutStrLn stderr ("unknown option: " ++ f)
      hPutStr stderr usage
      exitFailure
    Right cfg -> case files of
      [file] -> do
        ok <- readFile file >>= runScript cfg
        unless ok exitFailure
      _ -> hPutStr stderr usage >> exitFailure
