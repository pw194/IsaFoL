{-# LANGUAGE EmptyDataDecls, RankNTypes, ScopedTypeVariables #-}

module
  MIA_Solver(Int, Nat, Rat, Int_row, Linear_poly, Constraint(..),
              nat_of_integer, Eq_preprocess(..), lp_of_list, Mia_formula(..),
              dpll_mia_export, integers_of_rat, rat_of_integers)
  where {

import Prelude ((==), (/=), (<), (<=), (>=), (>), (+), (-), (*), (/), (**),
  (>>=), (>>), (=<<), (&&), (||), (^), (^^), (.), ($), ($!), (++), (!!), Eq,
  error, id, return, not, fst, snd, map, filter, concat, concatMap, reverse,
  zip, null, takeWhile, dropWhile, all, any, Integer, negate, abs, divMod,
  String, Bool(True, False), Maybe(Nothing, Just));
import Data.Bits ((.&.), (.|.), (.^.));
import qualified Prelude;
import qualified Data.Bits;
import qualified IArray;
import qualified Uint32;
import qualified Uint64;
import qualified Data_Bits;

newtype Int = Int_of_integer Integer;

integer_of_int :: Int -> Integer;
integer_of_int (Int_of_integer k) = k;

times_int :: Int -> Int -> Int;
times_int k l = Int_of_integer (integer_of_int k * integer_of_int l);

zero_int :: Int;
zero_int = Int_of_integer (0 :: Integer);

data Num = One | Bit0 Num | Bit1 Num;

one_int :: Int;
one_int = Int_of_integer (1 :: Integer);

class Times a where {
  times :: a -> a -> a;
};

equal_int :: Int -> Int -> Bool;
equal_int k l = integer_of_int k == integer_of_int l;

div_pos :: Int -> Int -> Int;
div_pos x y =
  let {
    xa = integer_of_int x;
    ya = integer_of_int y;
  } in Int_of_integer
         (if (0 :: Integer) <= xa then fst (divMod ( xa ) ( ya ))
           else (case divMod ( (negate xa) ) ( ya ) of {
                  (r, s) ->
                    (if s == (0 :: Integer) then negate r
                      else negate r - (1 :: Integer));
                }));

uminus_int :: Int -> Int;
uminus_int k = Int_of_integer (negate (integer_of_int k));

less_int :: Int -> Int -> Bool;
less_int k l = integer_of_int k < integer_of_int l;

abs_int :: Int -> Int;
abs_int i = (if less_int i zero_int then uminus_int i else i);

gcd_int :: Int -> Int -> Int;
gcd_int (Int_of_integer x) (Int_of_integer y) =
  Int_of_integer (Prelude.gcd x y);

lcm_int :: Int -> Int -> Int;
lcm_int a b =
  let {
    g = gcd_int a b;
  } in (if equal_int g zero_int then zero_int
         else div_pos (abs_int (times_int a b)) g);

class Zero a where {
  zero :: a;
};

class One a where {
  one :: a;
};

class (Times a) => Dvd a where {
};

class (One a, Zero a, Dvd a) => Gcda a where {
  gcd :: a -> a -> a;
  lcm :: a -> a -> a;
};

class (Gcda a) => Gcd a where {
};

instance Zero Int where {
  zero = zero_int;
};

instance One Int where {
  one = one_int;
};

instance Times Int where {
  times = times_int;
};

instance Dvd Int where {
};

instance Gcda Int where {
  gcd = gcd_int;
  lcm = lcm_int;
};

instance Gcd Int where {
};

instance Eq Int where {
  a == b = equal_int a b;
};

class Abs a where {
  absa :: a -> a;
};

instance Abs Int where {
  absa = abs_int;
};

minus_int :: Int -> Int -> Int;
minus_int k l = Int_of_integer (integer_of_int k - integer_of_int l);

plus_int :: Int -> Int -> Int;
plus_int k l = Int_of_integer (integer_of_int k + integer_of_int l);

class Uminus a where {
  uminus :: a -> a;
};

class Minus a where {
  minus :: a -> a -> a;
};

class Plus a where {
  plus :: a -> a -> a;
};

class (Plus a) => Semigroup_add a where {
};

class (Semigroup_add a) => Cancel_semigroup_add a where {
};

class (Semigroup_add a) => Ab_semigroup_add a where {
};

class (Ab_semigroup_add a, Cancel_semigroup_add a,
        Minus a) => Cancel_ab_semigroup_add a where {
};

class (Semigroup_add a, Zero a) => Monoid_add a where {
};

class (Ab_semigroup_add a, Monoid_add a) => Comm_monoid_add a where {
};

class (Cancel_ab_semigroup_add a,
        Comm_monoid_add a) => Cancel_comm_monoid_add a where {
};

class (Times a, Zero a) => Mult_zero a where {
};

class (Times a) => Semigroup_mult a where {
};

class (Ab_semigroup_add a, Semigroup_mult a) => Semiring a where {
};

class (Comm_monoid_add a, Mult_zero a, Semiring a) => Semiring_0 a where {
};

class (Cancel_comm_monoid_add a, Semiring_0 a) => Semiring_0_cancel a where {
};

class (Cancel_semigroup_add a, Minus a, Monoid_add a,
        Uminus a) => Group_add a where {
};

class (Cancel_comm_monoid_add a, Group_add a) => Ab_group_add a where {
};

class (Ab_group_add a, Semiring_0_cancel a) => Ring a where {
};

instance Plus Int where {
  plus = plus_int;
};

instance Semigroup_add Int where {
};

instance Cancel_semigroup_add Int where {
};

instance Ab_semigroup_add Int where {
};

instance Minus Int where {
  minus = minus_int;
};

instance Cancel_ab_semigroup_add Int where {
};

instance Monoid_add Int where {
};

instance Comm_monoid_add Int where {
};

instance Cancel_comm_monoid_add Int where {
};

instance Mult_zero Int where {
};

instance Semigroup_mult Int where {
};

instance Semiring Int where {
};

instance Semiring_0 Int where {
};

instance Semiring_0_cancel Int where {
};

instance Uminus Int where {
  uminus = uminus_int;
};

instance Group_add Int where {
};

instance Ab_group_add Int where {
};

instance Ring Int where {
};

class (One a, Semigroup_add a) => Numeral a where {
};

instance Numeral Int where {
};

class (One a, Times a) => Power a where {
};

instance Power Int where {
};

apsnd :: forall a b c. (a -> b) -> (c, a) -> (c, b);
apsnd f (x, y) = (x, f y);

divmod_integer :: Integer -> Integer -> (Integer, Integer);
divmod_integer k l =
  (if k == (0 :: Integer) then ((0 :: Integer), (0 :: Integer))
    else (if (0 :: Integer) < l
           then (if (0 :: Integer) < k then divMod ( k ) ( l )
                  else (case divMod ( (negate k) ) ( l ) of {
                         (r, s) ->
                           (if s == (0 :: Integer)
                             then (negate r, (0 :: Integer))
                             else (negate r - (1 :: Integer), l - s));
                       }))
           else (if l == (0 :: Integer) then ((0 :: Integer), k)
                  else apsnd negate
                         (if k < (0 :: Integer)
                           then divMod ( (negate k) ) ( (negate l) )
                           else (case divMod ( k ) ( (negate l) ) of {
                                  (r, s) ->
                                    (if s == (0 :: Integer)
                                      then (negate r, (0 :: Integer))
                                      else (negate r - (1 :: Integer),
     negate l - s));
                                })))));

divide_integer :: Integer -> Integer -> Integer;
divide_integer k l = fst (divmod_integer k l);

divide_int :: Int -> Int -> Int;
divide_int k l =
  Int_of_integer (divide_integer (integer_of_int k) (integer_of_int l));

class Divide a where {
  divide :: a -> a -> a;
};

instance Divide Int where {
  divide = divide_int;
};

modulo_integer :: Integer -> Integer -> Integer;
modulo_integer k l = snd (divmod_integer k l);

modulo_int :: Int -> Int -> Int;
modulo_int k l =
  Int_of_integer (modulo_integer (integer_of_int k) (integer_of_int l));

class (Divide a, Dvd a) => Modulo a where {
  modulo :: a -> a -> a;
};

instance Modulo Int where {
  modulo = modulo_int;
};

less_eq_int :: Int -> Int -> Bool;
less_eq_int k l = integer_of_int k <= integer_of_int l;

class Ord a where {
  less_eq :: a -> a -> Bool;
  less :: a -> a -> Bool;
};

instance Ord Int where {
  less_eq = less_eq_int;
  less = less_int;
};

class (Semiring_0 a) => Semiring_no_zero_divisors a where {
};

class (Semigroup_mult a, Power a) => Monoid_mult a where {
};

class (Monoid_mult a, Numeral a, Semiring a) => Semiring_numeral a where {
};

class (One a, Zero a) => Zero_neq_one a where {
};

class (Semiring_numeral a, Semiring_0 a, Zero_neq_one a) => Semiring_1 a where {
};

class (Semiring_1 a,
        Semiring_no_zero_divisors a) => Semiring_1_no_zero_divisors a where {
};

class (Semigroup_mult a) => Ab_semigroup_mult a where {
};

class (Ab_semigroup_mult a, Semiring a) => Comm_semiring a where {
};

class (Comm_semiring a, Semiring_0 a) => Comm_semiring_0 a where {
};

class (Comm_semiring_0 a,
        Semiring_0_cancel a) => Comm_semiring_0_cancel a where {
};

class (Semiring_0_cancel a, Semiring_1 a) => Semiring_1_cancel a where {
};

class (Ab_semigroup_mult a, Monoid_mult a, Dvd a) => Comm_monoid_mult a where {
};

class (Comm_monoid_mult a, Comm_semiring_0 a,
        Semiring_1 a) => Comm_semiring_1 a where {
};

class (Comm_semiring_0_cancel a, Comm_semiring_1 a,
        Semiring_1_cancel a) => Comm_semiring_1_cancel a where {
};

class (Comm_semiring_1_cancel a,
        Semiring_1_no_zero_divisors a) => Semidom a where {
};

instance Semiring_no_zero_divisors Int where {
};

instance Monoid_mult Int where {
};

instance Semiring_numeral Int where {
};

instance Zero_neq_one Int where {
};

instance Semiring_1 Int where {
};

instance Semiring_1_no_zero_divisors Int where {
};

instance Ab_semigroup_mult Int where {
};

instance Comm_semiring Int where {
};

instance Comm_semiring_0 Int where {
};

instance Comm_semiring_0_cancel Int where {
};

instance Semiring_1_cancel Int where {
};

instance Comm_monoid_mult Int where {
};

instance Comm_semiring_1 Int where {
};

instance Comm_semiring_1_cancel Int where {
};

instance Semidom Int where {
};

class (Ord a) => Preorder a where {
};

class (Preorder a) => Order a where {
};

instance Preorder Int where {
};

instance Order Int where {
};

class (Comm_semiring_0_cancel a, Ring a) => Comm_ring a where {
};

instance Comm_ring Int where {
};

normalize_int :: Int -> Int;
normalize_int = abs_int;

sgn_int :: Int -> Int;
sgn_int i =
  (if equal_int i zero_int then zero_int
    else (if less_int zero_int i then one_int else uminus_int one_int));

unit_factor_int :: Int -> Int;
unit_factor_int = sgn_int;

class (Semiring_no_zero_divisors a) => Semiring_no_zero_divisors_cancel a where {
};

class (One a, Zero a, Divide a) => Divide_trivial a where {
};

class (Divide_trivial a, Semidom a,
        Semiring_no_zero_divisors_cancel a) => Semidom_divide a where {
};

class Unit_factor a where {
  unit_factor :: a -> a;
};

class (Semidom_divide a, Unit_factor a) => Semidom_divide_unit_factor a where {
};

class (Semidom_divide a) => Algebraic_semidom a where {
};

class (Algebraic_semidom a,
        Semidom_divide_unit_factor a) => Normalization_semidom a where {
  normalizeb :: a -> a;
};

class (Gcda a, Comm_semiring_1 a) => Comm_monoid_gcd a where {
};

class (Normalization_semidom a, Comm_monoid_gcd a) => Semiring_gcd a where {
};

class (Gcd a, Semiring_gcd a) => Semiring_Gcd a where {
};

instance Comm_monoid_gcd Int where {
};

instance Semiring_no_zero_divisors_cancel Int where {
};

instance Divide_trivial Int where {
};

instance Semidom_divide Int where {
};

instance Unit_factor Int where {
  unit_factor = unit_factor_int;
};

instance Semidom_divide_unit_factor Int where {
};

instance Algebraic_semidom Int where {
};

instance Normalization_semidom Int where {
  normalizeb = normalize_int;
};

instance Semiring_gcd Int where {
};

instance Semiring_Gcd Int where {
};

class (Order a) => Linorder a where {
};

instance Linorder Int where {
};

class (Comm_semiring_1_cancel a, Modulo a) => Semiring_modulo a where {
};

class (Divide_trivial a, Semiring_modulo a) => Semiring_modulo_trivial a where {
};

class (Algebraic_semidom a,
        Semiring_modulo_trivial a) => Semidom_modulo a where {
};

instance Semiring_modulo Int where {
};

instance Semiring_modulo_trivial Int where {
};

instance Semidom_modulo Int where {
};

class (Ab_semigroup_add a, Order a) => Ordered_ab_semigroup_add a where {
};

class (Ordered_ab_semigroup_add a) => Strict_ordered_ab_semigroup_add a where {
};

class (Cancel_ab_semigroup_add a,
        Strict_ordered_ab_semigroup_add a) => Ordered_cancel_ab_semigroup_add a where {
};

class (Ordered_cancel_ab_semigroup_add a) => Ordered_ab_semigroup_add_imp_le a where {
};

class (Comm_monoid_add a,
        Strict_ordered_ab_semigroup_add a) => Strict_ordered_comm_monoid_add a where {
};

class (Comm_monoid_add a,
        Ordered_ab_semigroup_add a) => Ordered_comm_monoid_add a where {
};

class (Ordered_cancel_ab_semigroup_add a, Ordered_comm_monoid_add a,
        Strict_ordered_comm_monoid_add a) => Ordered_cancel_comm_monoid_add a where {
};

class (Cancel_comm_monoid_add a, Ordered_ab_semigroup_add_imp_le a,
        Ordered_cancel_comm_monoid_add a) => Ordered_ab_semigroup_monoid_add_imp_le a where {
};

class (Ab_group_add a,
        Ordered_ab_semigroup_monoid_add_imp_le a) => Ordered_ab_group_add a where {
};

instance Ordered_ab_semigroup_add Int where {
};

instance Strict_ordered_ab_semigroup_add Int where {
};

instance Ordered_cancel_ab_semigroup_add Int where {
};

instance Ordered_ab_semigroup_add_imp_le Int where {
};

instance Strict_ordered_comm_monoid_add Int where {
};

instance Ordered_comm_monoid_add Int where {
};

instance Ordered_cancel_comm_monoid_add Int where {
};

instance Ordered_ab_semigroup_monoid_add_imp_le Int where {
};

instance Ordered_ab_group_add Int where {
};

class (Abs a, Ordered_ab_group_add a) => Ordered_ab_group_add_abs a where {
};

instance Ordered_ab_group_add_abs Int where {
};

newtype Nat = Nat Integer;

integer_of_nat :: Nat -> Integer;
integer_of_nat (Nat x) = x;

equal_nat :: Nat -> Nat -> Bool;
equal_nat m n = integer_of_nat m == integer_of_nat n;

instance Eq Nat where {
  a == b = equal_nat a b;
};

min :: forall a. (Ord a) => a -> a -> a;
min a b = (if less_eq a b then a else b);

less_eq_nat :: Nat -> Nat -> Bool;
less_eq_nat m n = integer_of_nat m <= integer_of_nat n;

less_nat :: Nat -> Nat -> Bool;
less_nat m n = integer_of_nat m < integer_of_nat n;

instance Ord Nat where {
  less_eq = less_eq_nat;
  less = less_nat;
};

inf_nat :: Nat -> Nat -> Nat;
inf_nat = min;

class Inf a where {
  inf :: a -> a -> a;
};

instance Inf Nat where {
  inf = inf_nat;
};

max :: forall a. (Ord a) => a -> a -> a;
max a b = (if less_eq a b then b else a);

sup_nat :: Nat -> Nat -> Nat;
sup_nat = max;

class Sup a where {
  sup :: a -> a -> a;
};

instance Sup Nat where {
  sup = sup_nat;
};

instance Preorder Nat where {
};

instance Order Nat where {
};

class (Sup a, Order a) => Semilattice_sup a where {
};

class (Inf a, Order a) => Semilattice_inf a where {
};

class (Semilattice_inf a, Semilattice_sup a) => Lattice a where {
};

instance Semilattice_sup Nat where {
};

instance Semilattice_inf Nat where {
};

instance Lattice Nat where {
};

ceq_nat :: Maybe (Nat -> Nat -> Bool);
ceq_nat = Just equal_nat;

class Ceq a where {
  ceq :: Maybe (a -> a -> Bool);
};

instance Ceq Nat where {
  ceq = ceq_nat;
};

newtype Phantom a b = Phantom b;

data Set_impla = Set_Choose | Set_Collect | Set_DList | Set_RBT | Set_Monada;

set_impl_nat :: Phantom Nat Set_impla;
set_impl_nat = Phantom Set_RBT;

class Set_impl a where {
  set_impl :: Phantom a Set_impla;
};

instance Set_impl Nat where {
  set_impl = set_impl_nat;
};

instance Linorder Nat where {
};

data Ordera = Eqa | Lt | Gt;

comparator_of :: forall a. (Eq a, Linorder a) => a -> a -> Ordera;
comparator_of x y = (if less x y then Lt else (if x == y then Eqa else Gt));

compare_nat :: Nat -> Nat -> Ordera;
compare_nat = comparator_of;

ccompare_nat :: Maybe (Nat -> Nat -> Ordera);
ccompare_nat = Just compare_nat;

class Ccompare a where {
  ccompare :: Maybe (a -> a -> Ordera);
};

instance Ccompare Nat where {
  ccompare = ccompare_nat;
};

data Mapping_impla = Mapping_Choose | Mapping_Assoc_List | Mapping_RBT
  | Mapping_Mapping;

mapping_impl_nat :: Phantom Nat Mapping_impla;
mapping_impl_nat = Phantom Mapping_RBT;

class Mapping_impl a where {
  mapping_impl :: Phantom a Mapping_impla;
};

instance Mapping_impl Nat where {
  mapping_impl = mapping_impl_nat;
};

newtype Rat = Frct (Int, Int);

quotient_of :: Rat -> (Int, Int);
quotient_of (Frct x) = x;

equal_rat :: Rat -> Rat -> Bool;
equal_rat a b = quotient_of a == quotient_of b;

instance Eq Rat where {
  a == b = equal_rat a b;
};

times_rat :: Rat -> Rat -> Rat;
times_rat p q =
  Frct (case quotient_of p of {
         (a, c) ->
           (case quotient_of q of {
             (b, d) ->
               let {
                 g1 = gcd_int a d;
                 g2 = gcd_int b c;
               } in (times_int (div_pos a g1) (div_pos b g2),
                      times_int (div_pos c g2) (div_pos d g1));
           });
       });

instance Times Rat where {
  times = times_rat;
};

instance Dvd Rat where {
};

abs_rat :: Rat -> Rat;
abs_rat p = Frct (case quotient_of p of {
                   (a, b) -> (abs_int a, b);
                 });

instance Abs Rat where {
  absa = abs_rat;
};

one_rat :: Rat;
one_rat = Frct (one_int, one_int);

instance One Rat where {
  one = one_rat;
};

sgn_rat :: Rat -> Rat;
sgn_rat p = Frct (sgn_int (fst (quotient_of p)), one_int);

class Sgn a where {
  sgn :: a -> a;
};

instance Sgn Rat where {
  sgn = sgn_rat;
};

uminus_rat :: Rat -> Rat;
uminus_rat p = Frct (case quotient_of p of {
                      (a, b) -> (uminus_int a, b);
                    });

minus_rat :: Rat -> Rat -> Rat;
minus_rat p q =
  Frct (case quotient_of p of {
         (a, c) ->
           (case quotient_of q of {
             (b, d) ->
               let {
                 g = gcd_int c d;
               } in (if equal_int g one_int
                      then (minus_int (times_int a d) (times_int b c),
                             times_int c d)
                      else let {
                             ca = div_pos c g;
                             t = minus_int (times_int a (div_pos d g))
                                   (times_int b ca);
                             g2 = gcd_int t g;
                           } in (div_pos t g2, times_int ca (div_pos d g2)));
           });
       });

zero_rat :: Rat;
zero_rat = Frct (zero_int, one_int);

plus_rat :: Rat -> Rat -> Rat;
plus_rat p q =
  Frct (case quotient_of p of {
         (a, c) ->
           (case quotient_of q of {
             (b, d) ->
               let {
                 g = gcd_int c d;
               } in (if equal_int g one_int
                      then (plus_int (times_int a d) (times_int b c),
                             times_int c d)
                      else let {
                             ca = div_pos c g;
                             t = plus_int (times_int a (div_pos d g))
                                   (times_int b ca);
                             g2 = gcd_int t g;
                           } in (div_pos t g2, times_int ca (div_pos d g2)));
           });
       });

class (Comm_semiring_1_cancel a) => Comm_semiring_1_cancel_crossproduct a where {
};

class (Ring a,
        Semiring_no_zero_divisors_cancel a) => Ring_no_zero_divisors a where {
};

class (Group_add a, Numeral a) => Neg_numeral a where {
};

class (Neg_numeral a, Ring a, Semiring_1_cancel a) => Ring_1 a where {
};

class (Ring_1 a, Ring_no_zero_divisors a,
        Semiring_1_no_zero_divisors a) => Ring_1_no_zero_divisors a where {
};

class (Comm_ring a, Comm_semiring_1_cancel a, Ring_1 a) => Comm_ring_1 a where {
};

class (Comm_ring_1 a, Ring_1_no_zero_divisors a, Semidom a,
        Comm_semiring_1_cancel_crossproduct a) => Idom a where {
};

instance Plus Rat where {
  plus = plus_rat;
};

instance Semigroup_add Rat where {
};

instance Cancel_semigroup_add Rat where {
};

instance Ab_semigroup_add Rat where {
};

instance Minus Rat where {
  minus = minus_rat;
};

instance Cancel_ab_semigroup_add Rat where {
};

instance Zero Rat where {
  zero = zero_rat;
};

instance Monoid_add Rat where {
};

instance Comm_monoid_add Rat where {
};

instance Cancel_comm_monoid_add Rat where {
};

instance Mult_zero Rat where {
};

instance Semigroup_mult Rat where {
};

instance Semiring Rat where {
};

instance Semiring_0 Rat where {
};

instance Semiring_0_cancel Rat where {
};

instance Ab_semigroup_mult Rat where {
};

instance Comm_semiring Rat where {
};

instance Comm_semiring_0 Rat where {
};

instance Comm_semiring_0_cancel Rat where {
};

instance Power Rat where {
};

instance Monoid_mult Rat where {
};

instance Numeral Rat where {
};

instance Semiring_numeral Rat where {
};

instance Zero_neq_one Rat where {
};

instance Semiring_1 Rat where {
};

instance Semiring_1_cancel Rat where {
};

instance Comm_monoid_mult Rat where {
};

instance Comm_semiring_1 Rat where {
};

instance Comm_semiring_1_cancel Rat where {
};

instance Comm_semiring_1_cancel_crossproduct Rat where {
};

instance Semiring_no_zero_divisors Rat where {
};

instance Semiring_1_no_zero_divisors Rat where {
};

instance Semiring_no_zero_divisors_cancel Rat where {
};

instance Uminus Rat where {
  uminus = uminus_rat;
};

instance Group_add Rat where {
};

instance Ab_group_add Rat where {
};

instance Ring Rat where {
};

instance Ring_no_zero_divisors Rat where {
};

instance Neg_numeral Rat where {
};

instance Ring_1 Rat where {
};

instance Ring_1_no_zero_divisors Rat where {
};

instance Comm_ring Rat where {
};

instance Comm_ring_1 Rat where {
};

instance Semidom Rat where {
};

instance Idom Rat where {
};

inverse_rat :: Rat -> Rat;
inverse_rat p =
  Frct (case quotient_of p of {
         (a, b) ->
           (if equal_int a zero_int then (zero_int, one_int)
             else (times_int (sgn_int a) b, abs_int a));
       });

divide_rat :: Rat -> Rat -> Rat;
divide_rat p q =
  Frct (case quotient_of p of {
         (a, c) ->
           (case quotient_of q of {
             (b, d) ->
               (if equal_int b zero_int then (zero_int, one_int)
                 else let {
                        ba = times_int (sgn_int b) d;
                        da = abs_int b;
                        g1 = gcd_int a da;
                        g2 = gcd_int ba c;
                      } in (times_int (div_pos a g1) (div_pos ba g2),
                             times_int (div_pos c g2) (div_pos da g1)));
           });
       });

class (Divide a) => Inverse a where {
  inverse :: a -> a;
};

class (Idom a) => Ufd a where {
};

class (Inverse a, Divide_trivial a,
        Ring_1_no_zero_divisors a) => Division_ring a where {
};

class (Idom a, Semidom_divide a) => Idom_divide a where {
};

class (Division_ring a, Idom_divide a, Ufd a) => Field a where {
};

instance Ufd Rat where {
};

instance Divide Rat where {
  divide = divide_rat;
};

instance Divide_trivial Rat where {
};

instance Inverse Rat where {
  inverse = inverse_rat;
};

instance Division_ring Rat where {
};

instance Semidom_divide Rat where {
};

instance Idom_divide Rat where {
};

instance Field Rat where {
};

less_eq_rat :: Rat -> Rat -> Bool;
less_eq_rat p q =
  (case quotient_of p of {
    (a, c) -> (case quotient_of q of {
                (b, d) -> less_eq_int (times_int a d) (times_int c b);
              });
  });

less_rat :: Rat -> Rat -> Bool;
less_rat p q =
  (case quotient_of p of {
    (a, c) -> (case quotient_of q of {
                (b, d) -> less_int (times_int a d) (times_int c b);
              });
  });

class (Abs a, Minus a, Uminus a, Zero a, Ord a) => Abs_if a where {
};

instance Ord Rat where {
  less_eq = less_eq_rat;
  less = less_rat;
};

instance Abs_if Rat where {
};

class (Semiring_1 a) => Semiring_char_0 a where {
};

class (Semiring_char_0 a, Ring_1 a) => Ring_char_0 a where {
};

instance Semiring_char_0 Rat where {
};

instance Ring_char_0 Rat where {
};

instance Preorder Rat where {
};

instance Order Rat where {
};

class (Order a) => No_bot a where {
};

instance No_bot Rat where {
};

class (Order a) => No_top a where {
};

instance No_top Rat where {
};

instance Linorder Rat where {
};

class (Abs a, Sgn a, Idom a) => Idom_abs_sgn a where {
};

instance Idom_abs_sgn Rat where {
};

class (Ordered_comm_monoid_add a, Semiring a) => Ordered_semiring a where {
};

class (Ordered_semiring a, Semiring_0 a) => Ordered_semiring_0 a where {
};

class (Ordered_cancel_ab_semigroup_add a, Ordered_semiring_0 a,
        Semiring_0_cancel a) => Ordered_cancel_semiring a where {
};

class (Ordered_ab_group_add a, Ordered_cancel_semiring a,
        Ring a) => Ordered_ring a where {
};

instance Ordered_ab_semigroup_add Rat where {
};

instance Strict_ordered_ab_semigroup_add Rat where {
};

instance Ordered_cancel_ab_semigroup_add Rat where {
};

instance Ordered_comm_monoid_add Rat where {
};

instance Ordered_semiring Rat where {
};

instance Ordered_semiring_0 Rat where {
};

instance Ordered_cancel_semiring Rat where {
};

instance Ordered_ab_semigroup_add_imp_le Rat where {
};

instance Strict_ordered_comm_monoid_add Rat where {
};

instance Ordered_cancel_comm_monoid_add Rat where {
};

instance Ordered_ab_semigroup_monoid_add_imp_le Rat where {
};

instance Ordered_ab_group_add Rat where {
};

instance Ordered_ring Rat where {
};

class (Field a, Ring_char_0 a) => Field_char_0 a where {
};

instance Field_char_0 Rat where {
};

class (Order a, Zero_neq_one a) => Zero_less_one a where {
};

instance Zero_less_one Rat where {
};

scaleRat_rat :: Rat -> Rat -> Rat;
scaleRat_rat x y = times_rat x y;

class ScaleRat a where {
  scaleRat :: Rat -> a -> a;
};

class (Ab_group_add a, ScaleRat a) => Rational_vector a where {
};

class (Order a, Rational_vector a) => Ordered_rational_vector a where {
};

class (Ordered_ab_semigroup_add a, Linorder a,
        Ordered_rational_vector a) => Linordered_rational_vector a where {
};

class (One a, Linordered_rational_vector a) => Lrv a where {
};

instance ScaleRat Rat where {
  scaleRat = scaleRat_rat;
};

instance Rational_vector Rat where {
};

instance Ordered_rational_vector Rat where {
};

instance Linordered_rational_vector Rat where {
};

instance Lrv Rat where {
};

class (Field a, Idom_abs_sgn a) => Field_abs_sgn a where {
};

instance Field_abs_sgn Rat where {
};

class (Order a) => Dense_order a where {
};

instance Dense_order Rat where {
};

class (Ordered_cancel_ab_semigroup_add a, Ordered_semiring a,
        Semiring_0_cancel a) => Ordered_semiring_strict a where {
};

class (Ordered_ab_semigroup_add a,
        Linorder a) => Linordered_ab_semigroup_add a where {
};

class (Linordered_ab_semigroup_add a,
        Ordered_ab_semigroup_add_imp_le a) => Linordered_cancel_ab_semigroup_add a where {
};

class (Linordered_cancel_ab_semigroup_add a,
        Ordered_ab_semigroup_monoid_add_imp_le a,
        Ordered_cancel_semiring a) => Linordered_semiring a where {
};

class (Linordered_semiring a,
        Ordered_semiring_strict a) => Linordered_semiring_strict a where {
};

class (Ordered_semiring_0 a, Semiring_1 a,
        Zero_less_one a) => Ordered_semiring_1 a where {
};

class (Ordered_semiring_1 a,
        Ordered_semiring_strict a) => Ordered_semiring_1_strict a where {
};

class (Linordered_semiring a,
        Ordered_semiring_1 a) => Linordered_semiring_1 a where {
};

class (Linordered_semiring_1 a, Linordered_semiring_strict a,
        Ordered_semiring_1_strict a) => Linordered_semiring_1_strict a where {
};

class (Linordered_cancel_ab_semigroup_add a,
        Ordered_ab_group_add a) => Linordered_ab_group_add a where {
};

class (Linordered_ab_group_add a, Ordered_ab_group_add_abs a, Abs_if a,
        Linordered_semiring a, Ordered_ring a) => Linordered_ring a where {
};

class (Linordered_ring a, Linordered_semiring_strict a,
        Ring_no_zero_divisors a) => Linordered_ring_strict a where {
};

class (Ordered_semiring_0 a,
        Ordered_semiring_strict a) => Semiring_real_line a where {
};

class (Semiring_real_line a,
        Ordered_semiring_1 a) => Semiring_1_real_line a where {
};

class (Comm_semiring_0 a, Ordered_semiring a) => Ordered_comm_semiring a where {
};

class (Comm_semiring_0_cancel a, Ordered_cancel_semiring a,
        Ordered_comm_semiring a) => Ordered_cancel_comm_semiring a where {
};

class (Ordered_cancel_comm_semiring a,
        Ordered_semiring_strict a) => Ordered_comm_semiring_strict a where {
};

class (Linordered_semiring_strict a,
        Ordered_comm_semiring_strict a) => Linordered_comm_semiring_strict a where {
};

class (Semiring_char_0 a, Linorder a, Comm_semiring_1 a,
        Ordered_comm_semiring a,
        Ordered_semiring_1 a) => Linordered_nonzero_semiring a where {
};

class (Linordered_comm_semiring_strict a, Linordered_nonzero_semiring a,
        Semidom a) => Linordered_semidom a where {
};

class (Comm_ring a, Ordered_cancel_comm_semiring a,
        Ordered_ring a) => Ordered_comm_ring a where {
};

class (Ordered_ab_group_add_abs a, Ordered_ring a) => Ordered_ring_abs a where {
};

class (Ring_char_0 a, Semiring_1_real_line a, Idom_abs_sgn a,
        Linordered_ring_strict a, Linordered_semidom a,
        Linordered_semiring_1_strict a, Ordered_comm_ring a,
        Ordered_ring_abs a) => Linordered_idom a where {
};

instance Ordered_semiring_strict Rat where {
};

instance Linordered_ab_semigroup_add Rat where {
};

instance Linordered_cancel_ab_semigroup_add Rat where {
};

instance Linordered_semiring Rat where {
};

instance Linordered_semiring_strict Rat where {
};

instance Ordered_semiring_1 Rat where {
};

instance Ordered_semiring_1_strict Rat where {
};

instance Linordered_semiring_1 Rat where {
};

instance Linordered_semiring_1_strict Rat where {
};

instance Ordered_ab_group_add_abs Rat where {
};

instance Linordered_ab_group_add Rat where {
};

instance Linordered_ring Rat where {
};

instance Linordered_ring_strict Rat where {
};

instance Semiring_real_line Rat where {
};

instance Semiring_1_real_line Rat where {
};

instance Ordered_comm_semiring Rat where {
};

instance Ordered_cancel_comm_semiring Rat where {
};

instance Ordered_comm_semiring_strict Rat where {
};

instance Linordered_comm_semiring_strict Rat where {
};

instance Linordered_nonzero_semiring Rat where {
};

instance Linordered_semidom Rat where {
};

instance Ordered_comm_ring Rat where {
};

instance Ordered_ring_abs Rat where {
};

instance Linordered_idom Rat where {
};

class (Dense_order a, No_bot a, No_top a) => Unbounded_dense_order a where {
};

class (Dense_order a, Linorder a) => Dense_linorder a where {
};

class (Dense_linorder a,
        Unbounded_dense_order a) => Unbounded_dense_linorder a where {
};

class (Field_abs_sgn a, Field_char_0 a, Unbounded_dense_linorder a,
        Linordered_idom a) => Linordered_field a where {
};

instance Unbounded_dense_order Rat where {
};

instance Dense_linorder Rat where {
};

instance Unbounded_dense_linorder Rat where {
};

instance Linordered_field Rat where {
};

class (Linordered_field a) => Archimedean_field a where {
};

class (Archimedean_field a) => Floor_ceiling a where {
  floor :: a -> Int;
};

floor_rat :: Rat -> Int;
floor_rat p = (case quotient_of p of {
                (a, b) -> div_pos a b;
              });

instance Archimedean_field Rat where {
};

instance Floor_ceiling Rat where {
  floor = floor_rat;
};

data Atom a = Leq Nat a | Geq Nat a;

equal_atom :: forall a. (Eq a) => Atom a -> Atom a -> Bool;
equal_atom (Leq x11 x12) (Geq x21 x22) = False;
equal_atom (Geq x21 x22) (Leq x11 x12) = False;
equal_atom (Geq x21 x22) (Geq y21 y22) = equal_nat x21 y21 && x22 == y22;
equal_atom (Leq x11 x12) (Leq y11 y12) = equal_nat x11 y11 && x12 == y12;

ceq_atom :: forall a. (Eq a) => Maybe (Atom a -> Atom a -> Bool);
ceq_atom = Just equal_atom;

instance (Eq a) => Ceq (Atom a) where {
  ceq = ceq_atom;
};

set_impl_atom :: forall a. Phantom (Atom a) Set_impla;
set_impl_atom = Phantom Set_RBT;

instance Set_impl (Atom a) where {
  set_impl = set_impl_atom;
};

comparator_atom :: forall a. (a -> a -> Ordera) -> Atom a -> Atom a -> Ordera;
comparator_atom comp_a (Leq x xa) (Leq y ya) = (case comparator_of x y of {
         Eqa -> comp_a xa ya;
         Lt -> Lt;
         Gt -> Gt;
       });
comparator_atom comp_a (Leq x xa) (Geq yb yc) = Lt;
comparator_atom comp_a (Geq x xa) (Leq y ya) = Gt;
comparator_atom comp_a (Geq x xa) (Geq yb yc) = (case comparator_of x yb of {
          Eqa -> comp_a xa yc;
          Lt -> Lt;
          Gt -> Gt;
        });

ccompare_atom :: forall a. (Ccompare a) => Maybe (Atom a -> Atom a -> Ordera);
ccompare_atom = (case ccompare of {
                  Nothing -> Nothing;
                  Just comp_a -> Just (comparator_atom comp_a);
                });

instance (Ccompare a) => Ccompare (Atom a) where {
  ccompare = ccompare_atom;
};

data QDelta = Q Rat | QD Rat Rat;

equal_QDelta :: QDelta -> QDelta -> Bool;
equal_QDelta (Q r) (Q s) = equal_rat r s;
equal_QDelta (QD r d) (QD s e) = equal_rat r s && equal_rat d e;
equal_QDelta (Q r) (QD s e) =
  equal_rat r s && equal_int (fst (quotient_of e)) zero_int;
equal_QDelta (QD r d) (Q s) =
  equal_rat r s && equal_int (fst (quotient_of d)) zero_int;

instance Eq QDelta where {
  a == b = equal_QDelta a b;
};

one_QDelta :: QDelta;
one_QDelta = Q one_rat;

instance One QDelta where {
  one = one_QDelta;
};

plus_QDelta :: QDelta -> QDelta -> QDelta;
plus_QDelta (Q r) (Q s) = Q (plus_rat r s);
plus_QDelta (QD r d) (QD s e) = QD (plus_rat r s) (plus_rat d e);
plus_QDelta (Q r) (QD s e) = QD (plus_rat r s) e;
plus_QDelta (QD r d) (Q s) = QD (plus_rat r s) d;

instance Plus QDelta where {
  plus = plus_QDelta;
};

zero_QDelta :: QDelta;
zero_QDelta = Q zero_rat;

instance Zero QDelta where {
  zero = zero_QDelta;
};

minus_QDelta :: QDelta -> QDelta -> QDelta;
minus_QDelta (Q r) (Q s) = Q (minus_rat r s);
minus_QDelta (QD r d) (QD s e) = QD (minus_rat r s) (minus_rat d e);
minus_QDelta (Q r) (QD s e) = QD (minus_rat r s) (uminus_rat e);
minus_QDelta (QD r d) (Q s) = QD (minus_rat r s) d;

instance Minus QDelta where {
  minus = minus_QDelta;
};

uminus_QDelta :: QDelta -> QDelta;
uminus_QDelta (Q r) = Q (uminus_rat r);
uminus_QDelta (QD r d) = QD (uminus_rat r) (uminus_rat d);

instance Uminus QDelta where {
  uminus = uminus_QDelta;
};

less_eq_QDelta :: QDelta -> QDelta -> Bool;
less_eq_QDelta (Q r) (Q s) = less_eq_rat r s;
less_eq_QDelta (QD r d) (QD s e) =
  less_rat r s || equal_rat r s && less_eq_rat d e;
less_eq_QDelta (Q r) (QD s e) =
  less_rat r s || equal_rat r s && less_eq_rat zero_rat e;
less_eq_QDelta (QD r d) (Q s) =
  less_rat r s || equal_rat r s && less_eq_rat d zero_rat;

less_QDelta :: QDelta -> QDelta -> Bool;
less_QDelta (Q r) (Q s) = less_rat r s;
less_QDelta (QD r d) (QD s e) = less_rat r s || equal_rat r s && less_rat d e;
less_QDelta (Q r) (QD s e) =
  less_rat r s || equal_rat r s && less_rat zero_rat e;
less_QDelta (QD r d) (Q s) =
  less_rat r s || equal_rat r s && less_rat d zero_rat;

instance Ord QDelta where {
  less_eq = less_eq_QDelta;
  less = less_QDelta;
};

instance Preorder QDelta where {
};

instance Order QDelta where {
};

instance Semigroup_add QDelta where {
};

instance Cancel_semigroup_add QDelta where {
};

instance Monoid_add QDelta where {
};

instance Group_add QDelta where {
};

instance Linorder QDelta where {
};

instance Ab_semigroup_add QDelta where {
};

instance Cancel_ab_semigroup_add QDelta where {
};

instance Comm_monoid_add QDelta where {
};

instance Cancel_comm_monoid_add QDelta where {
};

instance Ab_group_add QDelta where {
};

scaleRat_QDelta :: Rat -> QDelta -> QDelta;
scaleRat_QDelta c (Q r) = Q (times_rat c r);
scaleRat_QDelta c (QD r d) = QD (times_rat c r) (times_rat c d);

instance ScaleRat QDelta where {
  scaleRat = scaleRat_QDelta;
};

instance Rational_vector QDelta where {
};

instance Ordered_rational_vector QDelta where {
};

instance Ordered_ab_semigroup_add QDelta where {
};

instance Linordered_rational_vector QDelta where {
};

instance Lrv QDelta where {
};

ccompare_QDelta :: Maybe (QDelta -> QDelta -> Ordera);
ccompare_QDelta = Just comparator_of;

instance Ccompare QDelta where {
  ccompare = ccompare_QDelta;
};

equality_prod ::
  forall a b. (a -> a -> Bool) -> (b -> b -> Bool) -> (a, b) -> (a, b) -> Bool;
equality_prod eq_a eq_b (x, xa) (y, ya) = eq_a x y && eq_b xa ya;

ceq_prod :: forall a b. (Ceq a, Ceq b) => Maybe ((a, b) -> (a, b) -> Bool);
ceq_prod = (case ceq of {
             Nothing -> Nothing;
             Just eq_a -> (case ceq of {
                            Nothing -> Nothing;
                            Just eq_b -> Just (equality_prod eq_a eq_b);
                          });
           });

instance (Ceq a, Ceq b) => Ceq (a, b) where {
  ceq = ceq_prod;
};

of_phantom :: forall a b. Phantom a b -> b;
of_phantom (Phantom x) = x;

set_impl_choose2 :: Set_impla -> Set_impla -> Set_impla;
set_impl_choose2 Set_Monada Set_Monada = Set_Monada;
set_impl_choose2 Set_RBT Set_RBT = Set_RBT;
set_impl_choose2 Set_DList Set_DList = Set_DList;
set_impl_choose2 Set_Collect Set_Collect = Set_Collect;
set_impl_choose2 x y = Set_Choose;

set_impl_prod ::
  forall a b. (Set_impl a, Set_impl b) => Phantom (a, b) Set_impla;
set_impl_prod =
  Phantom
    (set_impl_choose2 (of_phantom (set_impl :: Phantom a Set_impla))
      (of_phantom (set_impl :: Phantom b Set_impla)));

instance (Set_impl a, Set_impl b) => Set_impl (a, b) where {
  set_impl = set_impl_prod;
};

comparator_prod ::
  forall a b.
    (a -> a -> Ordera) -> (b -> b -> Ordera) -> (a, b) -> (a, b) -> Ordera;
comparator_prod comp_a comp_b (x, xa) (y, ya) = (case comp_a x y of {
          Eqa -> comp_b xa ya;
          Lt -> Lt;
          Gt -> Gt;
        });

ccompare_prod ::
  forall a b. (Ccompare a, Ccompare b) => Maybe ((a, b) -> (a, b) -> Ordera);
ccompare_prod =
  (case ccompare of {
    Nothing -> Nothing;
    Just comp_a -> (case ccompare of {
                     Nothing -> Nothing;
                     Just comp_b -> Just (comparator_prod comp_a comp_b);
                   });
  });

instance (Ccompare a, Ccompare b) => Ccompare (a, b) where {
  ccompare = ccompare_prod;
};

one_integer :: Integer;
one_integer = (1 :: Integer);

instance One Integer where {
  one = one_integer;
};

instance Plus Integer where {
  plus = (\ a b -> a + b);
};

instance Zero Integer where {
  zero = (0 :: Integer);
};

instance Times Integer where {
  times = (\ a b -> a * b);
};

instance Power Integer where {
};

instance Ord Integer where {
  less_eq = (\ a b -> a <= b);
  less = (\ a b -> a < b);
};

instance Preorder Integer where {
};

instance Order Integer where {
};

instance Semigroup_add Integer where {
};

instance Monoid_add Integer where {
};

instance Semigroup_mult Integer where {
};

instance Monoid_mult Integer where {
};

instance Linorder Integer where {
};

data Literal a = Pos a | Neg a;

equal_literal :: forall a. (Eq a) => Literal a -> Literal a -> Bool;
equal_literal (Pos x1) (Neg x2) = False;
equal_literal (Neg x2) (Pos x1) = False;
equal_literal (Neg x2) (Neg y2) = x2 == y2;
equal_literal (Pos x1) (Pos y1) = x1 == y1;

instance (Eq a) => Eq (Literal a) where {
  a == b = equal_literal a b;
};

ceq_literal :: forall a. (Eq a) => Maybe (Literal a -> Literal a -> Bool);
ceq_literal = Just equal_literal;

instance (Eq a) => Ceq (Literal a) where {
  ceq = ceq_literal;
};

set_impl_literal :: forall a. Phantom (Literal a) Set_impla;
set_impl_literal = Phantom Set_DList;

instance Set_impl (Literal a) where {
  set_impl = set_impl_literal;
};

ccompare_literal :: forall a. Maybe (Literal a -> Literal a -> Ordera);
ccompare_literal = Nothing;

instance Ccompare (Literal a) where {
  ccompare = ccompare_literal;
};

newtype Int_row = Abs_int_row (Int, [(Nat, Int)]);

int_row_rep :: Int_row -> (Int, [(Nat, Int)]);
int_row_rep (Abs_int_row x) = x;

normalize :: (Int, Int) -> (Int, Int);
normalize p =
  let {
    a = gcd_int (fst p) (snd p);
  } in (if less_int zero_int (snd p) then (div_pos (fst p) a, div_pos (snd p) a)
         else (if equal_int (snd p) zero_int then (zero_int, one_int)
                else (uminus_int (div_pos (fst p) a),
                       uminus_int (div_pos (snd p) a))));

fract :: Int -> Int -> Rat;
fract a b = Frct (normalize (a, b));

int_row_to_rat :: (Int, [(Nat, Int)]) -> [(Nat, Rat)];
int_row_to_rat r = map (\ (x, a) -> (x, fract a (fst r))) (snd r);

newtype Linear_poly = LP_Int Int_row;

lp_entries :: Linear_poly -> [(Nat, Rat)];
lp_entries (LP_Int r) = int_row_to_rat (int_row_rep r);

equal_linear_poly :: Linear_poly -> Linear_poly -> Bool;
equal_linear_poly p q = lp_entries p == lp_entries q;

data Constraint = LT Linear_poly Rat | GT Linear_poly Rat | LEQ Linear_poly Rat
  | GEQ Linear_poly Rat | EQ Linear_poly Rat;

equal_constraint :: Constraint -> Constraint -> Bool;
equal_constraint (GEQ x41 x42) (EQ x51 x52) = False;
equal_constraint (EQ x51 x52) (GEQ x41 x42) = False;
equal_constraint (LEQ x31 x32) (EQ x51 x52) = False;
equal_constraint (EQ x51 x52) (LEQ x31 x32) = False;
equal_constraint (LEQ x31 x32) (GEQ x41 x42) = False;
equal_constraint (GEQ x41 x42) (LEQ x31 x32) = False;
equal_constraint (GT x21 x22) (EQ x51 x52) = False;
equal_constraint (EQ x51 x52) (GT x21 x22) = False;
equal_constraint (GT x21 x22) (GEQ x41 x42) = False;
equal_constraint (GEQ x41 x42) (GT x21 x22) = False;
equal_constraint (GT x21 x22) (LEQ x31 x32) = False;
equal_constraint (LEQ x31 x32) (GT x21 x22) = False;
equal_constraint (LT x11 x12) (EQ x51 x52) = False;
equal_constraint (EQ x51 x52) (LT x11 x12) = False;
equal_constraint (LT x11 x12) (GEQ x41 x42) = False;
equal_constraint (GEQ x41 x42) (LT x11 x12) = False;
equal_constraint (LT x11 x12) (LEQ x31 x32) = False;
equal_constraint (LEQ x31 x32) (LT x11 x12) = False;
equal_constraint (LT x11 x12) (GT x21 x22) = False;
equal_constraint (GT x21 x22) (LT x11 x12) = False;
equal_constraint (EQ x51 x52) (EQ y51 y52) =
  equal_linear_poly x51 y51 && equal_rat x52 y52;
equal_constraint (GEQ x41 x42) (GEQ y41 y42) =
  equal_linear_poly x41 y41 && equal_rat x42 y42;
equal_constraint (LEQ x31 x32) (LEQ y31 y32) =
  equal_linear_poly x31 y31 && equal_rat x32 y32;
equal_constraint (GT x21 x22) (GT y21 y22) =
  equal_linear_poly x21 y21 && equal_rat x22 y22;
equal_constraint (LT x11 x12) (LT y11 y12) =
  equal_linear_poly x11 y11 && equal_rat x12 y12;

data Mia_atom a = ArithAtom Constraint | BoolAtom a;

equal_mia_atom :: forall a. (Eq a) => Mia_atom a -> Mia_atom a -> Bool;
equal_mia_atom (ArithAtom x1) (BoolAtom x2) = False;
equal_mia_atom (BoolAtom x2) (ArithAtom x1) = False;
equal_mia_atom (BoolAtom x2) (BoolAtom y2) = x2 == y2;
equal_mia_atom (ArithAtom x1) (ArithAtom y1) = equal_constraint x1 y1;

instance (Eq a) => Eq (Mia_atom a) where {
  a == b = equal_mia_atom a b;
};

ceq_mia_atom :: forall a. (Eq a) => Maybe (Mia_atom a -> Mia_atom a -> Bool);
ceq_mia_atom = Just equal_mia_atom;

instance (Eq a) => Ceq (Mia_atom a) where {
  ceq = ceq_mia_atom;
};

set_impl_mia_atom :: forall a. Phantom (Mia_atom a) Set_impla;
set_impl_mia_atom = Phantom Set_DList;

instance Set_impl (Mia_atom a) where {
  set_impl = set_impl_mia_atom;
};

ccompare_mia_atom :: forall a. Maybe (Mia_atom a -> Mia_atom a -> Ordera);
ccompare_mia_atom = Nothing;

instance Ccompare (Mia_atom a) where {
  ccompare = ccompare_mia_atom;
};

data Eqd_index = Ineqa Nat | FIneq Nat | SIneq Nat | TmpSIneq Nat;

equal_eqd_index :: Eqd_index -> Eqd_index -> Bool;
equal_eqd_index (SIneq x3) (TmpSIneq x4) = False;
equal_eqd_index (TmpSIneq x4) (SIneq x3) = False;
equal_eqd_index (FIneq x2) (TmpSIneq x4) = False;
equal_eqd_index (TmpSIneq x4) (FIneq x2) = False;
equal_eqd_index (FIneq x2) (SIneq x3) = False;
equal_eqd_index (SIneq x3) (FIneq x2) = False;
equal_eqd_index (Ineqa x1) (TmpSIneq x4) = False;
equal_eqd_index (TmpSIneq x4) (Ineqa x1) = False;
equal_eqd_index (Ineqa x1) (SIneq x3) = False;
equal_eqd_index (SIneq x3) (Ineqa x1) = False;
equal_eqd_index (Ineqa x1) (FIneq x2) = False;
equal_eqd_index (FIneq x2) (Ineqa x1) = False;
equal_eqd_index (TmpSIneq x4) (TmpSIneq y4) = equal_nat x4 y4;
equal_eqd_index (SIneq x3) (SIneq y3) = equal_nat x3 y3;
equal_eqd_index (FIneq x2) (FIneq y2) = equal_nat x2 y2;
equal_eqd_index (Ineqa x1) (Ineqa y1) = equal_nat x1 y1;

instance Eq Eqd_index where {
  a == b = equal_eqd_index a b;
};

comparator_eqd_index :: Eqd_index -> Eqd_index -> Ordera;
comparator_eqd_index (Ineqa x) (Ineqa y) = comparator_of x y;
comparator_eqd_index (Ineqa x) (FIneq ya) = Lt;
comparator_eqd_index (Ineqa x) (SIneq yb) = Lt;
comparator_eqd_index (Ineqa x) (TmpSIneq yc) = Lt;
comparator_eqd_index (FIneq x) (Ineqa y) = Gt;
comparator_eqd_index (FIneq x) (FIneq ya) = comparator_of x ya;
comparator_eqd_index (FIneq x) (SIneq yb) = Lt;
comparator_eqd_index (FIneq x) (TmpSIneq yc) = Lt;
comparator_eqd_index (SIneq x) (Ineqa y) = Gt;
comparator_eqd_index (SIneq x) (FIneq ya) = Gt;
comparator_eqd_index (SIneq x) (SIneq yb) = comparator_of x yb;
comparator_eqd_index (SIneq x) (TmpSIneq yc) = Lt;
comparator_eqd_index (TmpSIneq x) (Ineqa y) = Gt;
comparator_eqd_index (TmpSIneq x) (FIneq ya) = Gt;
comparator_eqd_index (TmpSIneq x) (SIneq yb) = Gt;
comparator_eqd_index (TmpSIneq x) (TmpSIneq yc) = comparator_of x yc;

compare_eqd_index :: Eqd_index -> Eqd_index -> Ordera;
compare_eqd_index = comparator_eqd_index;

le_of_comp :: forall a. (a -> a -> Ordera) -> a -> a -> Bool;
le_of_comp acomp x y = (case acomp x y of {
                         Eqa -> True;
                         Lt -> True;
                         Gt -> False;
                       });

less_eq_eqd_index :: Eqd_index -> Eqd_index -> Bool;
less_eq_eqd_index = le_of_comp compare_eqd_index;

lt_of_comp :: forall a. (a -> a -> Ordera) -> a -> a -> Bool;
lt_of_comp acomp x y = (case acomp x y of {
                         Eqa -> False;
                         Lt -> True;
                         Gt -> False;
                       });

less_eqd_index :: Eqd_index -> Eqd_index -> Bool;
less_eqd_index = lt_of_comp compare_eqd_index;

instance Ord Eqd_index where {
  less_eq = less_eq_eqd_index;
  less = less_eqd_index;
};

instance Preorder Eqd_index where {
};

instance Order Eqd_index where {
};

ceq_eqd_index :: Maybe (Eqd_index -> Eqd_index -> Bool);
ceq_eqd_index = Just equal_eqd_index;

instance Ceq Eqd_index where {
  ceq = ceq_eqd_index;
};

set_impl_eqd_index :: Phantom Eqd_index Set_impla;
set_impl_eqd_index = Phantom Set_RBT;

instance Set_impl Eqd_index where {
  set_impl = set_impl_eqd_index;
};

instance Linorder Eqd_index where {
};

ccompare_eqd_index :: Maybe (Eqd_index -> Eqd_index -> Ordera);
ccompare_eqd_index = Just comparator_eqd_index;

instance Ccompare Eqd_index where {
  ccompare = ccompare_eqd_index;
};

mapping_impl_eqd_index :: Phantom Eqd_index Mapping_impla;
mapping_impl_eqd_index = Phantom Mapping_RBT;

instance Mapping_impl Eqd_index where {
  mapping_impl = mapping_impl_eqd_index;
};

data Simplex_obs =
  Simplex_Obs [Nat] (Nat -> QDelta) (Nat -> Nat) (Nat -> Nat)
    (Bool -> Nat -> [Nat]);

data Simplex_heuristics =
  Make_simplex_heuristics String Nat Nat (Simplex_obs -> Maybe Nat)
    (Simplex_obs -> Bool -> Nat -> Maybe Nat);

newtype Simplex_configuration = Abs_heuristics Simplex_heuristics;

obs_amount :: Simplex_obs -> Nat -> QDelta;
obs_amount (Simplex_Obs x1 x2 x3 x4 x5) = x2;

obs_viol :: Simplex_obs -> [Nat];
obs_viol (Simplex_Obs x1 x2 x3 x4 x5) = x1;

obs_col_count :: Simplex_obs -> Nat -> Nat;
obs_col_count (Simplex_Obs x1 x2 x3 x4 x5) = x4;

obs_cands :: Simplex_obs -> Bool -> Nat -> [Nat];
obs_cands (Simplex_Obs x1 x2 x3 x4 x5) = x5;

fold :: forall a b. (a -> b -> b) -> [a] -> b -> b;
fold f [] s = s;
fold f (x : xs) s = fold f xs (f x s);

min_by :: forall a b. (Linorder b) => (a -> b) -> [a] -> Maybe a;
min_by f xs =
  (case xs of {
    [] -> Nothing;
    x : ys ->
      Just (snd (fold (\ y m -> let {
                                  fy = f y;
                                } in (if less fy (fst m) then (fy, y) else m))
                  ys (f x, x)));
  });

enter_min_col :: Simplex_obs -> Bool -> Nat -> Maybe Nat;
enter_min_col ob inc x_i = min_by (obs_col_count ob) (obs_cands ob inc x_i);

max_by :: forall a b. (Linorder b) => (a -> b) -> [a] -> Maybe a;
max_by f xs =
  (case xs of {
    [] -> Nothing;
    x : ys ->
      Just (snd (fold (\ y m -> let {
                                  fy = f y;
                                } in (if less (fst m) fy then (fy, y) else m))
                  ys (f x, x)));
  });

nat_of_integer :: Integer -> Nat;
nat_of_integer k = Nat (max (0 :: Integer) k);

dantzig_configuration :: Simplex_configuration;
dantzig_configuration =
  Abs_heuristics
    (Make_simplex_heuristics "largest violation" (nat_of_integer (4 :: Integer))
      (nat_of_integer (64 :: Integer))
      (\ ob -> max_by (obs_amount ob) (obs_viol ob)) enter_min_col);

default_simplex_configuration :: Simplex_configuration;
default_simplex_configuration = dantzig_configuration;

data Eq_preprocess = Preprocess_Eqs | No_Preprocess;

lira_solver_cfg_eq_preprocess ::
  Eq_preprocess -> (Simplex_configuration, Eq_preprocess);
lira_solver_cfg_eq_preprocess f = (default_simplex_configuration, f);

class Lira_solver_config a where {
  lira_solver_cfg :: a -> (Simplex_configuration, Eq_preprocess);
};

instance Lira_solver_config Eq_preprocess where {
  lira_solver_cfg = lira_solver_cfg_eq_preprocess;
};

data Lia_backend_solver = BB_Solver | BB_Pre_Solver;

default_lia_backend_solver :: Lia_backend_solver;
default_lia_backend_solver = BB_Pre_Solver;

class Default a where {
  defaulta :: a;
};

instance Default Lia_backend_solver where {
  defaulta = default_lia_backend_solver;
};

newtype Vec_impl a = Abs_vec_impl (Nat, IArray.IArray a);

newtype Vec a = Vec_impl (Vec_impl a);

data Ineq a = Ineq (Vec a) Bool a;

ineq_row :: forall a. Ineq a -> Vec a;
ineq_row (Ineq x1 x2 x3) = x1;

ineq_rhs :: forall a. Ineq a -> a;
ineq_rhs (Ineq x1 x2 x3) = x3;

zero_nat :: Nat;
zero_nat = Nat (0 :: Integer);

rep_vec_impl :: forall a. Vec_impl a -> (Nat, IArray.IArray a);
rep_vec_impl (Abs_vec_impl x) = x;

scalar_prod_main ::
  forall a.
    (Semiring_0 a) => Integer ->
                        (Integer -> a) -> (Integer -> a) -> Integer -> a -> a;
scalar_prod_main n v w i s =
  (if i == n then s
    else scalar_prod_main n v w (i + (1 :: Integer))
           (plus s (times (v i) (w i))));

scalar_prod_gen ::
  forall a. (Semiring_0 a) => Integer -> (Integer -> a) -> (Integer -> a) -> a;
scalar_prod_gen n v w = scalar_prod_main n v w (0 :: Integer) zero;

scalar_prod_impl :: forall a. (Semiring_0 a) => Vec_impl a -> Vec_impl a -> a;
scalar_prod_impl xa xc =
  (case rep_vec_impl xa of {
    (n, v) ->
      (\ (_, w) ->
        scalar_prod_gen (integer_of_nat n) (\ i -> IArray.sub (v, i))
          (\ i -> IArray.sub (w, i)));
  })
    (rep_vec_impl xc);

dim_vec_impl :: forall a. Vec_impl a -> Nat;
dim_vec_impl xa = fst (rep_vec_impl xa);

scalar_prod :: forall a. (Semiring_0 a) => Vec a -> Vec a -> a;
scalar_prod (Vec_impl v) (Vec_impl w) =
  (if equal_nat (dim_vec_impl v) (dim_vec_impl w) then scalar_prod_impl v w
    else (error :: forall a. String -> (() -> a) -> a)
           "scalar-prod on vectors of different dimension"
           (\ _ -> scalar_prod (Vec_impl v) (Vec_impl w)));

foldr :: forall a b. (a -> b -> b) -> [a] -> b -> b;
foldr f [] = id;
foldr f (x : xs) = f x . foldr f xs;

nat :: Int -> Nat;
nat = nat_of_integer . integer_of_int;

bromberger_shift :: [Ineq Rat] -> Vec Rat -> Vec Rat -> Nat;
bromberger_shift u d x =
  foldr (\ c k ->
          max k (nat (plus_int
                       (floor_rat
                         (divide_rat
                           (minus_rat (scalar_prod (ineq_row c) x) (ineq_rhs c))
                           (uminus_rat (scalar_prod (ineq_row c) d))))
                       one_int)))
    u zero_nat;

sub :: forall a. IArray.IArray a -> Nat -> a;
sub asa n = IArray.sub (asa, integer_of_nat n);

vec_index_impl :: forall a. Vec_impl a -> Nat -> a;
vec_index_impl xa = (case rep_vec_impl xa of {
                      (_, a) -> sub a;
                    });

vec_index :: forall a. Vec a -> Nat -> a;
vec_index (Vec_impl v) i = vec_index_impl v i;

dim_vec :: forall a. Vec a -> Nat;
dim_vec (Vec_impl v) = dim_vec_impl v;

of_fun :: forall a. (Nat -> a) -> Nat -> IArray.IArray a;
of_fun f n = IArray.tabulate (integer_of_nat n, f . nat_of_integer);

vec_of_fun :: forall a. Nat -> (Nat -> a) -> Vec_impl a;
vec_of_fun xb xc = Abs_vec_impl (xb, of_fun xc xb);

vec :: forall a. Nat -> (Nat -> a) -> Vec a;
vec n f = Vec_impl (vec_of_fun n f);

plus_vec :: forall a. (Plus a) => Vec a -> Vec a -> Vec a;
plus_vec v_1 v_2 =
  vec (dim_vec v_2) (\ i -> plus (vec_index v_1 i) (vec_index v_2 i));

map_prod :: forall a b c d. (a -> b) -> (c -> d) -> (a, c) -> (b, d);
map_prod f g (a, b) = (f a, g b);

divmod_nat :: Nat -> Nat -> (Nat, Nat);
divmod_nat m n =
  let {
    k = integer_of_nat m;
    l = integer_of_nat n;
  } in map_prod nat_of_integer nat_of_integer
         (if k == (0 :: Integer) then ((0 :: Integer), (0 :: Integer))
           else (if l == (0 :: Integer) then ((0 :: Integer), k)
                  else divMod ( k ) ( l )));

numeral :: forall a. (Numeral a) => Num -> a;
numeral One = one;
numeral (Bit0 n) = let {
                     m = numeral n;
                   } in plus m m;
numeral (Bit1 n) = let {
                     m = numeral n;
                   } in plus (plus m m) one;

of_nat :: forall a. (Semiring_1 a) => Nat -> a;
of_nat n =
  (if equal_nat n zero_nat then zero
    else (case divmod_nat n (nat_of_integer (2 :: Integer)) of {
           (m, q) -> let {
                       ma = times (numeral (Bit0 One)) (of_nat m);
                     } in (if equal_nat q zero_nat then ma else plus ma one);
         }));

smult_vec :: forall a. (Times a) => a -> Vec a -> Vec a;
smult_vec a v = vec (dim_vec v) (\ i -> times a (vec_index v i));

bromberger_back_gen ::
  (Vec Rat -> Vec Rat) ->
    (Nat -> Bool) -> Nat -> [Ineq Rat] -> Vec Rat -> (Nat -> Rat) -> Nat -> Rat;
bromberger_back_gen mlt zr n u d w =
  let {
    y = vec n (\ j -> (if zr j then zero_rat else w j));
    x0 = mlt y;
    x = plus_vec x0 (smult_vec (of_nat (bromberger_shift u d x0)) d);
  } in (\ i -> (if less_nat i n then vec_index x i else zero_rat));

ineq_strict :: forall a. Ineq a -> Bool;
ineq_strict (Ineq x1 x2 x3) = x2;

foldl :: forall a b. (a -> b -> a) -> a -> [b] -> a;
foldl f a [] = a;
foldl f a (x : xs) = foldl f (f a x) xs;

int_row_of_rat :: [(Nat, Rat)] -> (Int, [(Nat, Int)]);
int_row_of_rat xs =
  let {
    d = foldl (\ l xc -> lcm_int l (snd (quotient_of (snd xc)))) one_int xs;
  } in (d, map (\ (x, c) ->
                 (x, times_int (fst (quotient_of c))
                       (div_pos d (snd (quotient_of c)))))
             xs);

lp_merge_adj :: [(Nat, Rat)] -> [(Nat, Rat)];
lp_merge_adj ((x, a) : (y, b) : xs) =
  (if equal_nat x y then lp_merge_adj ((x, plus_rat a b) : xs)
    else (x, a) : lp_merge_adj ((y, b) : xs));
lp_merge_adj [] = [];
lp_merge_adj [v] = [v];

sorted_adj_gen :: forall a. (a -> a -> Bool) -> [a] -> Bool;
sorted_adj_gen p (x : y : zs) = p x y && sorted_adj_gen p (y : zs);
sorted_adj_gen p [] = True;
sorted_adj_gen p [v] = True;

lp_canonical :: [(Nat, Rat)] -> Bool;
lp_canonical xs =
  sorted_adj_gen less_nat (map fst xs) &&
    all (\ xc -> not (equal_int (fst (quotient_of (snd xc))) zero_int)) xs;

sequences :: forall a b. (Linorder b) => (a -> b) -> [a] -> [[a]];
sequences key (a : b : xs) =
  (if less (key b) (key a) then desc key b [a] xs
    else asc key b (\ ba -> a : ba) xs);
sequences key [x] = [[x]];
sequences key [] = [];

asc ::
  forall a b. (Linorder b) => (a -> b) -> a -> ([a] -> [a]) -> [a] -> [[a]];
asc key a asa (b : bs) =
  (if less_eq (key a) (key b) then asc key b (\ ys -> asa (a : ys)) bs
    else asa [a] : sequences key (b : bs));
asc key a asa [] = [asa [a]];

desc :: forall a b. (Linorder b) => (a -> b) -> a -> [a] -> [a] -> [[a]];
desc key a asa (b : bs) =
  (if less (key b) (key a) then desc key b (a : asa) bs
    else (a : asa) : sequences key (b : bs));
desc key a asa [] = [a : asa];

merge :: forall a b. (Linorder b) => (a -> b) -> [a] -> [a] -> [a];
merge key (a : asa) (b : bs) =
  (if less (key b) (key a) then b : merge key (a : asa) bs
    else a : merge key asa (b : bs));
merge key [] bs = bs;
merge key (v : va) [] = v : va;

merge_pairs :: forall a b. (Linorder b) => (a -> b) -> [[a]] -> [[a]];
merge_pairs key (a : b : xs) = merge key a b : merge_pairs key xs;
merge_pairs key [] = [];
merge_pairs key [v] = [v];

merge_all :: forall a b. (Linorder b) => (a -> b) -> [[a]] -> [a];
merge_all key [] = [];
merge_all key [x] = x;
merge_all key (v : vb : vc) = merge_all key (merge_pairs key (v : vb : vc));

msort_key :: forall a b. (Linorder b) => (a -> b) -> [a] -> [a];
msort_key key xs = merge_all key (sequences key xs);

sort_key :: forall a b. (Linorder b) => (a -> b) -> [a] -> [a];
sort_key key = msort_key key;

lp_normalize :: [(Nat, Rat)] -> [(Nat, Rat)];
lp_normalize xs =
  (if lp_canonical xs then xs
    else filter (\ xc -> not (equal_int (fst (quotient_of (snd xc))) zero_int))
           (lp_merge_adj (sort_key fst xs)));

int_row_of_list :: [(Nat, Rat)] -> Int_row;
int_row_of_list xa = Abs_int_row (int_row_of_rat (lp_normalize xa));

lp_of_list :: [(Nat, Rat)] -> Linear_poly;
lp_of_list xs = LP_Int (int_row_of_list xs);

map_filter :: forall a b. (a -> Maybe b) -> [a] -> [b];
map_filter f [] = [];
map_filter f (x : xs) = (case f x of {
                          Nothing -> map_filter f xs;
                          Just y -> y : map_filter f xs;
                        });

plus_nat :: Nat -> Nat -> Nat;
plus_nat m n = Nat (integer_of_nat m + integer_of_nat n);

one_nat :: Nat;
one_nat = Nat (1 :: Integer);

suc :: Nat -> Nat;
suc n = plus_nat n one_nat;

upt :: Nat -> Nat -> [Nat];
upt i j = (if less_nat i j then i : upt (suc i) j else []);

poly_of_vec :: Vec Rat -> Linear_poly;
poly_of_vec v =
  lp_of_list
    (map_filter
      (\ x ->
        (if not (equal_int (fst (quotient_of (vec_index v x))) zero_int)
          then Just (x, vec_index v x) else Nothing))
      (upt zero_nat (dim_vec v)));

ineq_to_constraint :: Ineq Rat -> Constraint;
ineq_to_constraint c =
  (if ineq_strict c then LT else LEQ) (poly_of_vec (ineq_row c)) (ineq_rhs c);

make_flipped_ineq :: Constraint -> Constraint;
make_flipped_ineq (GEQ p c) = LEQ p c;
make_flipped_ineq (LEQ p c) = GEQ p c;
make_flipped_ineq (EQ p c) = GEQ p c;

make_strict :: Constraint -> Constraint;
make_strict (GEQ p c) = GT p c;
make_strict (LEQ p c) = LT p c;
make_strict (LT v va) = LT v va;
make_strict (GT v va) = GT v va;
make_strict (EQ v va) = EQ v va;

is_nstrict :: Constraint -> Bool;
is_nstrict (GEQ uu uv) = True;
is_nstrict (LEQ uw ux) = True;
is_nstrict (LT v va) = False;
is_nstrict (GT v va) = False;
is_nstrict (EQ v va) = False;

make_ineq :: Constraint -> Constraint;
make_ineq (GEQ p c) = GEQ p c;
make_ineq (LEQ p c) = LEQ p c;
make_ineq (EQ p c) = LEQ p c;

is_strict :: Constraint -> Bool;
is_strict (GT uu uv) = True;
is_strict (LT uw ux) = True;
is_strict (LEQ v va) = False;
is_strict (GEQ v va) = False;
is_strict (EQ v va) = False;

index_constraint :: (Nat, Constraint) -> [(Eqd_index, Constraint)];
index_constraint (n, c) =
  (if is_nstrict c
    then [(Ineqa n, c), (FIneq n, make_flipped_ineq c),
           (TmpSIneq n, make_strict c)]
    else (if is_strict c then [(SIneq n, c)]
           else [(Ineqa n, make_ineq c), (FIneq n, make_flipped_ineq c)]));

is_equality :: Constraint -> Bool;
is_equality (EQ p c) = True;
is_equality (LT v va) = False;
is_equality (GT v va) = False;
is_equality (LEQ v va) = False;
is_equality (GEQ v va) = False;

length_tailrec :: forall a. [a] -> Nat -> Nat;
length_tailrec [] n = n;
length_tailrec (x : xs) n = length_tailrec xs (suc n);

size_list :: forall a. [a] -> Nat;
size_list xs = length_tailrec xs zero_nat;

init_constraints ::
  [Constraint] -> ([(Eqd_index, Constraint)], ([Nat], ([Nat], [Nat])));
init_constraints cs =
  let {
    ics = zip (upt zero_nat (size_list cs)) cs;
    icsa = concatMap index_constraint ics;
    ineqs =
      map_filter
        (\ x -> (if (is_nstrict . snd) x then Just (fst x) else Nothing)) ics;
    sneqs =
      map_filter
        (\ x -> (if (is_strict . snd) x then Just (fst x) else Nothing)) ics;
    eqs = map_filter
            (\ x -> (if (is_equality . snd) x then Just (fst x) else Nothing))
            ics;
  } in (icsa, (ineqs, (sneqs, eqs)));

data Ns_constraint a = LEQ_ns Linear_poly a | GEQ_ns Linear_poly a;

data Color = R | B;

data Rbta a b = Empty | Branch Color (Rbta a b) a b (Rbta a b);

newtype Mapping_rbt b a = Mapping_RBTa (Rbta b a);

newtype Alist b a = Alist [(b, a)];

data Mapping a b = Assoc_List_Mapping (Alist a b)
  | RBT_Mapping (Mapping_rbt a b) | Mapping (a -> Maybe b);

newtype Rbt b a = RBT (Rbta b a);

data Tidx =
  TIdx (Rbt Nat (Nat, Linear_poly)) (Rbt Nat Nat) (Rbt Nat (Rbt Nat ()));

data New_simplex_state a b =
  New_Simplex_State Tidx (Rbt Nat ()) (Mapping Nat (a, b)) (Mapping Nat (a, b))
    (Mapping Nat b) Bool (Maybe [a]);

newtype New_state b a = Abs_new_state (New_simplex_state b a);

newtype State a b = State_Indexed (New_state a b);

newtype Simplex_state a = Simplex_State
  ([Ns_constraint QDelta],
    ((Mapping a [(a, Atom QDelta)],
       (Mapping Nat QDelta -> Mapping Nat QDelta, [a])),
      State a QDelta));

heur_budget_constant :: Simplex_heuristics -> Nat;
heur_budget_constant (Make_simplex_heuristics x1 x2 x3 x4 x5) = x3;

rep_heuristics :: Simplex_configuration -> Simplex_heuristics;
rep_heuristics (Abs_heuristics x) = x;

heuristics_budget_constant :: Simplex_configuration -> Nat;
heuristics_budget_constant xa = heur_budget_constant (rep_heuristics xa);

heur_budget_factor :: Simplex_heuristics -> Nat;
heur_budget_factor (Make_simplex_heuristics x1 x2 x3 x4 x5) = x2;

heuristics_budget_factor :: Simplex_configuration -> Nat;
heuristics_budget_factor xa = heur_budget_factor (rep_heuristics xa);

times_nat :: Nat -> Nat -> Nat;
times_nat m n = Nat (integer_of_nat m * integer_of_nat n);

heuristics_budget :: Simplex_configuration -> [(Nat, Linear_poly)] -> Nat;
heuristics_budget cfg t =
  plus_nat (times_nat (heuristics_budget_factor cfg) (size_list t))
    (heuristics_budget_constant cfg);

heur_select_leaving :: Simplex_heuristics -> Simplex_obs -> Maybe Nat;
heur_select_leaving (Make_simplex_heuristics x1 x2 x3 x4 x5) = x4;

heuristics_leave :: Simplex_configuration -> Simplex_obs -> Maybe Nat;
heuristics_leave xa = heur_select_leaving (rep_heuristics xa);

heur_select_entering ::
  Simplex_heuristics -> Simplex_obs -> Bool -> Nat -> Maybe Nat;
heur_select_entering (Make_simplex_heuristics x1 x2 x3 x4 x5) = x5;

heuristics_enter ::
  Simplex_configuration -> Simplex_obs -> Bool -> Nat -> Maybe Nat;
heuristics_enter xa = heur_select_entering (rep_heuristics xa);

rep_new_state ::
  forall b a. (Zero a, Linorder a) => New_state b a -> New_simplex_state b a;
rep_new_state (Abs_new_state x) = x;

nss_ti :: forall a b. New_simplex_state a b -> Tidx;
nss_ti (New_Simplex_State x1 x2 x3 x4 x5 x6 x7) = x1;

ti_rows :: Tidx -> Rbt Nat (Nat, Linear_poly);
ti_rows (TIdx x1 x2 x3) = x1;

ti_lpos :: Tidx -> Rbt Nat Nat;
ti_lpos (TIdx x1 x2 x3) = x2;

rbt_lookup :: forall a b. (Ord a) => Rbta a b -> a -> Maybe b;
rbt_lookup Empty k = Nothing;
rbt_lookup (Branch uu l x y r) k =
  (if less k x then rbt_lookup l k
    else (if less x k then rbt_lookup r k else Just y));

impl_of :: forall b a. (Linorder b) => Rbt b a -> Rbta b a;
impl_of (RBT x) = x;

lookup :: forall a b. (Linorder a) => Rbt a b -> a -> Maybe b;
lookup x = rbt_lookup (impl_of x);

nss_row_of_lvar ::
  forall a b. New_simplex_state a b -> Nat -> Maybe (Nat, Linear_poly);
nss_row_of_lvar r x = (case lookup (ti_lpos (nss_ti r)) x of {
                        Nothing -> Nothing;
                        Just a -> lookup (ti_rows (nss_ti r)) a;
                      });

n_row_of_lvar ::
  forall a b.
    (Zero b, Linorder b) => New_state a b -> Nat -> Maybe (Nat, Linear_poly);
n_row_of_lvar n x = nss_row_of_lvar (rep_new_state n) x;

lhs :: (Nat, Linear_poly) -> Nat;
lhs (l, r) = l;

eq_idx_for_lvar_aux :: [(Nat, Linear_poly)] -> Nat -> Nat -> Nat;
eq_idx_for_lvar_aux [] x i = i;
eq_idx_for_lvar_aux (eq : t) x i =
  (if equal_nat (lhs eq) x then i
    else eq_idx_for_lvar_aux t x (plus_nat i one_nat));

eq_idx_for_lvar :: [(Nat, Linear_poly)] -> Nat -> Nat;
eq_idx_for_lvar t x = eq_idx_for_lvar_aux t x zero_nat;

minus_nat :: Nat -> Nat -> Nat;
minus_nat m n = Nat (max (0 :: Integer) (integer_of_nat m - integer_of_nat n));

nth :: forall a. [a] -> Nat -> a;
nth (x : xs) n =
  (if equal_nat n zero_nat then x else nth xs (minus_nat n one_nat));

eq_for_lvar_code :: [(Nat, Linear_poly)] -> Nat -> (Nat, Linear_poly);
eq_for_lvar_code t v = nth t (eq_idx_for_lvar t v);

gen_entries :: forall a b. [((a, b), Rbta a b)] -> Rbta a b -> [(a, b)];
gen_entries [] Empty = [];
gen_entries ((kv, t) : kvts) Empty = kv : gen_entries kvts t;
gen_entries kvts (Branch c l k v r) = gen_entries (((k, v), r) : kvts) l;

entriesa :: forall a b. Rbta a b -> [(a, b)];
entriesa = gen_entries [];

entries :: forall a b. (Linorder a) => Rbt a b -> [(a, b)];
entries x = entriesa (impl_of x);

ti_tab :: Tidx -> [(Nat, Linear_poly)];
ti_tab ti = map snd (entries (ti_rows ti));

t :: forall a b. (Zero b, Linorder b) => State a b -> [(Nat, Linear_poly)];
t (State_Indexed n) = ti_tab (nss_ti (rep_new_state n));

eq_for_lvar_state ::
  forall a b. (Zero b, Linorder b) => State a b -> Nat -> (Nat, Linear_poly);
eq_for_lvar_state (State_Indexed n) x =
  (case n_row_of_lvar n x of {
    Nothing -> eq_for_lvar_code (t (State_Indexed n)) x;
    Just e -> e;
  });

nss_oob :: forall a b. New_simplex_state a b -> Rbt Nat ();
nss_oob (New_Simplex_State x1 x2 x3 x4 x5 x6 x7) = x2;

nss_biu :: forall a b. New_simplex_state a b -> Mapping Nat (a, b);
nss_biu (New_Simplex_State x1 x2 x3 x4 x5 x6 x7) = x4;

nss_bil :: forall a b. New_simplex_state a b -> Mapping Nat (a, b);
nss_bil (New_Simplex_State x1 x2 x3 x4 x5 x6 x7) = x3;

nss_uc :: forall a b. New_simplex_state a b -> Maybe [a];
nss_uc (New_Simplex_State x1 x2 x3 x4 x5 x6 x7) = x7;

nss_v :: forall a b. New_simplex_state a b -> Mapping Nat b;
nss_v (New_Simplex_State x1 x2 x3 x4 x5 x6 x7) = x5;

nss_u :: forall a b. New_simplex_state a b -> Bool;
nss_u (New_Simplex_State x1 x2 x3 x4 x5 x6 x7) = x6;

ti_col :: Tidx -> Rbt Nat (Rbt Nat ());
ti_col (TIdx x1 x2 x3) = x3;

map_option :: forall a b. (a -> b) -> Maybe a -> Maybe b;
map_option f Nothing = Nothing;
map_option f (Just x2) = Just (f x2);

leub :: forall a. (Eq a) => (a -> a -> Bool) -> a -> Maybe a -> Bool;
leub lt c b = (case b of {
                Nothing -> True;
                Just ba -> lt c ba || c == ba;
              });

le_ubound :: forall a. (Eq a, Linorder a) => a -> Maybe a -> Bool;
le_ubound c b = leub less c b;

gelb :: forall a. (Eq a) => (a -> a -> Bool) -> a -> Maybe a -> Bool;
gelb lt c b = (case b of {
                Nothing -> True;
                Just ba -> lt ba c || ba == c;
              });

ge_lbound :: forall a. (Eq a, Linorder a) => a -> Maybe a -> Bool;
ge_lbound c b = gelb less c b;

in_bounds ::
  forall a b.
    (Eq b, Linorder b) => a -> (a -> b) -> (a -> Maybe b, a -> Maybe b) -> Bool;
in_bounds x v (lb, ub) = ge_lbound (v x) (lb x) && le_ubound (v x) (ub x);

rbt_comp_lookup :: forall a b. (a -> a -> Ordera) -> Rbta a b -> a -> Maybe b;
rbt_comp_lookup c Empty k = Nothing;
rbt_comp_lookup c (Branch uu l x y r) k = (case c k x of {
    Eqa -> Just y;
    Lt -> rbt_comp_lookup c l k;
    Gt -> rbt_comp_lookup c r k;
  });

impl_ofb :: forall b a. (Ccompare b) => Mapping_rbt b a -> Rbta b a;
impl_ofb (Mapping_RBTa x) = x;

the :: forall a. Maybe a -> a;
the (Just x2) = x2;

lookupc :: forall a b. (Ccompare a) => Mapping_rbt a b -> a -> Maybe b;
lookupc xa = rbt_comp_lookup (the ccompare) (impl_ofb xa);

impl_ofa :: forall b a. Alist b a -> [(b, a)];
impl_ofa (Alist x) = x;

map_of :: forall a b. (Eq a) => [(a, b)] -> a -> Maybe b;
map_of [] k = Nothing;
map_of ((l, v) : ps) k = (if l == k then Just v else map_of ps k);

lookupa :: forall a b. (Eq a) => Alist a b -> a -> Maybe b;
lookupa xa = map_of (impl_ofa xa);

lookupb :: forall a b. (Ccompare a, Eq a) => Mapping a b -> a -> Maybe b;
lookupb (RBT_Mapping t) = lookupc t;
lookupb (Assoc_List_Mapping al) = lookupa al;

map2fun :: forall a. (Zero a) => Mapping Nat a -> Nat -> a;
map2fun v = (\ x -> (case lookupb v x of {
                      Nothing -> zero;
                      Just y -> y;
                    }));

oob_cond ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => Mapping Nat (a, b) ->
                       Mapping Nat (a, b) -> Mapping Nat b -> Nat -> Bool;
oob_cond bil biu v x =
  not (in_bounds x (map2fun v)
        (map_option snd . lookupb bil, map_option snd . lookupb biu));

is_none :: forall a. Maybe a -> Bool;
is_none Nothing = True;
is_none (Just x) = False;

balance :: forall a b. Rbta a b -> a -> b -> Rbta a b -> Rbta a b;
balance (Branch R a w x b) s t (Branch R c y z d) =
  Branch R (Branch B a w x b) s t (Branch B c y z d);
balance (Branch R (Branch R a w x b) s t c) y z Empty =
  Branch R (Branch B a w x b) s t (Branch B c y z Empty);
balance (Branch R (Branch R a w x b) s t c) y z (Branch B va vb vc vd) =
  Branch R (Branch B a w x b) s t (Branch B c y z (Branch B va vb vc vd));
balance (Branch R Empty w x (Branch R b s t c)) y z Empty =
  Branch R (Branch B Empty w x b) s t (Branch B c y z Empty);
balance (Branch R (Branch B va vb vc vd) w x (Branch R b s t c)) y z Empty =
  Branch R (Branch B (Branch B va vb vc vd) w x b) s t (Branch B c y z Empty);
balance (Branch R Empty w x (Branch R b s t c)) y z (Branch B va vb vc vd) =
  Branch R (Branch B Empty w x b) s t (Branch B c y z (Branch B va vb vc vd));
balance (Branch R (Branch B ve vf vg vh) w x (Branch R b s t c)) y z
  (Branch B va vb vc vd) =
  Branch R (Branch B (Branch B ve vf vg vh) w x b) s t
    (Branch B c y z (Branch B va vb vc vd));
balance Empty w x (Branch R b s t (Branch R c y z d)) =
  Branch R (Branch B Empty w x b) s t (Branch B c y z d);
balance (Branch B va vb vc vd) w x (Branch R b s t (Branch R c y z d)) =
  Branch R (Branch B (Branch B va vb vc vd) w x b) s t (Branch B c y z d);
balance Empty w x (Branch R (Branch R b s t c) y z Empty) =
  Branch R (Branch B Empty w x b) s t (Branch B c y z Empty);
balance Empty w x (Branch R (Branch R b s t c) y z (Branch B va vb vc vd)) =
  Branch R (Branch B Empty w x b) s t (Branch B c y z (Branch B va vb vc vd));
balance (Branch B va vb vc vd) w x (Branch R (Branch R b s t c) y z Empty) =
  Branch R (Branch B (Branch B va vb vc vd) w x b) s t (Branch B c y z Empty);
balance (Branch B va vb vc vd) w x
  (Branch R (Branch R b s t c) y z (Branch B ve vf vg vh)) =
  Branch R (Branch B (Branch B va vb vc vd) w x b) s t
    (Branch B c y z (Branch B ve vf vg vh));
balance Empty s t Empty = Branch B Empty s t Empty;
balance Empty s t (Branch B va vb vc vd) =
  Branch B Empty s t (Branch B va vb vc vd);
balance Empty s t (Branch v Empty vb vc Empty) =
  Branch B Empty s t (Branch v Empty vb vc Empty);
balance Empty s t (Branch v (Branch B ve vf vg vh) vb vc Empty) =
  Branch B Empty s t (Branch v (Branch B ve vf vg vh) vb vc Empty);
balance Empty s t (Branch v Empty vb vc (Branch B vf vg vh vi)) =
  Branch B Empty s t (Branch v Empty vb vc (Branch B vf vg vh vi));
balance Empty s t (Branch v (Branch B ve vj vk vl) vb vc (Branch B vf vg vh vi))
  = Branch B Empty s t
      (Branch v (Branch B ve vj vk vl) vb vc (Branch B vf vg vh vi));
balance (Branch B va vb vc vd) s t Empty =
  Branch B (Branch B va vb vc vd) s t Empty;
balance (Branch B va vb vc vd) s t (Branch B ve vf vg vh) =
  Branch B (Branch B va vb vc vd) s t (Branch B ve vf vg vh);
balance (Branch B va vb vc vd) s t (Branch v Empty vf vg Empty) =
  Branch B (Branch B va vb vc vd) s t (Branch v Empty vf vg Empty);
balance (Branch B va vb vc vd) s t (Branch v (Branch B vi vj vk vl) vf vg Empty)
  = Branch B (Branch B va vb vc vd) s t
      (Branch v (Branch B vi vj vk vl) vf vg Empty);
balance (Branch B va vb vc vd) s t (Branch v Empty vf vg (Branch B vj vk vl vm))
  = Branch B (Branch B va vb vc vd) s t
      (Branch v Empty vf vg (Branch B vj vk vl vm));
balance (Branch B va vb vc vd) s t
  (Branch v (Branch B vi vn vo vp) vf vg (Branch B vj vk vl vm)) =
  Branch B (Branch B va vb vc vd) s t
    (Branch v (Branch B vi vn vo vp) vf vg (Branch B vj vk vl vm));
balance (Branch v Empty vb vc Empty) s t Empty =
  Branch B (Branch v Empty vb vc Empty) s t Empty;
balance (Branch v Empty vb vc (Branch B ve vf vg vh)) s t Empty =
  Branch B (Branch v Empty vb vc (Branch B ve vf vg vh)) s t Empty;
balance (Branch v (Branch B vf vg vh vi) vb vc Empty) s t Empty =
  Branch B (Branch v (Branch B vf vg vh vi) vb vc Empty) s t Empty;
balance (Branch v (Branch B vf vg vh vi) vb vc (Branch B ve vj vk vl)) s t Empty
  = Branch B (Branch v (Branch B vf vg vh vi) vb vc (Branch B ve vj vk vl)) s t
      Empty;
balance (Branch v Empty vf vg Empty) s t (Branch B va vb vc vd) =
  Branch B (Branch v Empty vf vg Empty) s t (Branch B va vb vc vd);
balance (Branch v Empty vf vg (Branch B vi vj vk vl)) s t (Branch B va vb vc vd)
  = Branch B (Branch v Empty vf vg (Branch B vi vj vk vl)) s t
      (Branch B va vb vc vd);
balance (Branch v (Branch B vj vk vl vm) vf vg Empty) s t (Branch B va vb vc vd)
  = Branch B (Branch v (Branch B vj vk vl vm) vf vg Empty) s t
      (Branch B va vb vc vd);
balance (Branch v (Branch B vj vk vl vm) vf vg (Branch B vi vn vo vp)) s t
  (Branch B va vb vc vd) =
  Branch B (Branch v (Branch B vj vk vl vm) vf vg (Branch B vi vn vo vp)) s t
    (Branch B va vb vc vd);

rbt_ins ::
  forall a b. (Ord a) => (a -> b -> b -> b) -> a -> b -> Rbta a b -> Rbta a b;
rbt_ins f k v Empty = Branch R Empty k v Empty;
rbt_ins f k v (Branch B l x y r) =
  (if less k x then balance (rbt_ins f k v l) x y r
    else (if less x k then balance l x y (rbt_ins f k v r)
           else Branch B l x (f k y v) r));
rbt_ins f k v (Branch R l x y r) =
  (if less k x then Branch R (rbt_ins f k v l) x y r
    else (if less x k then Branch R l x y (rbt_ins f k v r)
           else Branch R l x (f k y v) r));

paint :: forall a b. Color -> Rbta a b -> Rbta a b;
paint c Empty = Empty;
paint c (Branch uu l k v r) = Branch c l k v r;

rbt_insert_with_key ::
  forall a b. (Ord a) => (a -> b -> b -> b) -> a -> b -> Rbta a b -> Rbta a b;
rbt_insert_with_key f k v t = paint B (rbt_ins f k v t);

rbt_insert :: forall a b. (Ord a) => a -> b -> Rbta a b -> Rbta a b;
rbt_insert = rbt_insert_with_key (\ _ _ nv -> nv);

insert :: forall a b. (Linorder a) => a -> b -> Rbt a b -> Rbt a b;
insert xc xd xe = RBT (rbt_insert xc xd (impl_of xe));

balance_right :: forall a b. Rbta a b -> a -> b -> Rbta a b -> Rbta a b;
balance_right a k x (Branch R b s y c) = Branch R a k x (Branch B b s y c);
balance_right (Branch B a k x b) s y Empty =
  balance (Branch R a k x b) s y Empty;
balance_right (Branch B a k x b) s y (Branch B va vb vc vd) =
  balance (Branch R a k x b) s y (Branch B va vb vc vd);
balance_right (Branch R a k x (Branch B b s y c)) t z Empty =
  Branch R (balance (paint R a) k x b) s y (Branch B c t z Empty);
balance_right (Branch R a k x (Branch B b s y c)) t z (Branch B va vb vc vd) =
  Branch R (balance (paint R a) k x b) s y
    (Branch B c t z (Branch B va vb vc vd));
balance_right Empty k x Empty = Empty;
balance_right (Branch R va vb vc Empty) k x Empty = Empty;
balance_right (Branch R va vb vc (Branch R ve vf vg vh)) k x Empty = Empty;
balance_right Empty k x (Branch B va vb vc vd) = Empty;
balance_right (Branch R ve vf vg Empty) k x (Branch B va vb vc vd) = Empty;
balance_right (Branch R ve vf vg (Branch R vi vj vk vl)) k x
  (Branch B va vb vc vd) = Empty;

balance_left :: forall a b. Rbta a b -> a -> b -> Rbta a b -> Rbta a b;
balance_left (Branch R a k x b) s y c = Branch R (Branch B a k x b) s y c;
balance_left Empty k x (Branch B a s y b) =
  balance Empty k x (Branch R a s y b);
balance_left (Branch B va vb vc vd) k x (Branch B a s y b) =
  balance (Branch B va vb vc vd) k x (Branch R a s y b);
balance_left Empty k x (Branch R (Branch B a s y b) t z c) =
  Branch R (Branch B Empty k x a) s y (balance b t z (paint R c));
balance_left (Branch B va vb vc vd) k x (Branch R (Branch B a s y b) t z c) =
  Branch R (Branch B (Branch B va vb vc vd) k x a) s y
    (balance b t z (paint R c));
balance_left Empty k x Empty = Empty;
balance_left Empty k x (Branch R Empty vb vc vd) = Empty;
balance_left Empty k x (Branch R (Branch R ve vf vg vh) vb vc vd) = Empty;
balance_left (Branch B va vb vc vd) k x Empty = Empty;
balance_left (Branch B va vb vc vd) k x (Branch R Empty vf vg vh) = Empty;
balance_left (Branch B va vb vc vd) k x
  (Branch R (Branch R vi vj vk vl) vf vg vh) = Empty;

combine :: forall a b. Rbta a b -> Rbta a b -> Rbta a b;
combine Empty x = x;
combine (Branch v va vb vc vd) Empty = Branch v va vb vc vd;
combine (Branch R a k x b) (Branch R c s y d) =
  (case combine b c of {
    Empty -> Branch R a k x (Branch R Empty s y d);
    Branch R b2 t z c2 -> Branch R (Branch R a k x b2) t z (Branch R c2 s y d);
    Branch B b2 t z c2 -> Branch R a k x (Branch R (Branch B b2 t z c2) s y d);
  });
combine (Branch B a k x b) (Branch B c s y d) =
  (case combine b c of {
    Empty -> balance_left a k x (Branch B Empty s y d);
    Branch R b2 t z c2 -> Branch R (Branch B a k x b2) t z (Branch B c2 s y d);
    Branch B b2 t z c2 ->
      balance_left a k x (Branch B (Branch B b2 t z c2) s y d);
  });
combine (Branch B va vb vc vd) (Branch R b k x c) =
  Branch R (combine (Branch B va vb vc vd) b) k x c;
combine (Branch R a k x b) (Branch B va vb vc vd) =
  Branch R a k x (combine b (Branch B va vb vc vd));

rbt_del :: forall a b. (Ord a) => a -> Rbta a b -> Rbta a b;
rbt_del x Empty = Empty;
rbt_del x (Branch c a y s b) =
  (if less x y then rbt_del_from_left x a y s b
    else (if less y x then rbt_del_from_right x a y s b else combine a b));

rbt_del_from_left ::
  forall a b. (Ord a) => a -> Rbta a b -> a -> b -> Rbta a b -> Rbta a b;
rbt_del_from_left x (Branch B lt z v rt) y s b =
  balance_left (rbt_del x (Branch B lt z v rt)) y s b;
rbt_del_from_left x Empty y s b = Branch R (rbt_del x Empty) y s b;
rbt_del_from_left x (Branch R va vb vc vd) y s b =
  Branch R (rbt_del x (Branch R va vb vc vd)) y s b;

rbt_del_from_right ::
  forall a b. (Ord a) => a -> Rbta a b -> a -> b -> Rbta a b -> Rbta a b;
rbt_del_from_right x a y s (Branch B lt z v rt) =
  balance_right a y s (rbt_del x (Branch B lt z v rt));
rbt_del_from_right x a y s Empty = Branch R a y s (rbt_del x Empty);
rbt_del_from_right x a y s (Branch R va vb vc vd) =
  Branch R a y s (rbt_del x (Branch R va vb vc vd));

rbt_delete :: forall a b. (Ord a) => a -> Rbta a b -> Rbta a b;
rbt_delete k t = paint B (rbt_del k t);

delete :: forall a b. (Linorder a) => a -> Rbt a b -> Rbt a b;
delete xb xc = RBT (rbt_delete xb (impl_of xc));

oob_refresh ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => Tidx ->
                       Mapping Nat (a, b) ->
                         Mapping Nat (a, b) ->
                           Mapping Nat b -> Nat -> Rbt Nat () -> Rbt Nat ();
oob_refresh ti bil biu v x oob =
  (if not (is_none (lookup (ti_lpos ti) x)) && oob_cond bil biu v x
    then insert x () oob else delete x oob);

gen_keys :: forall a b. [(a, Rbta a b)] -> Rbta a b -> [a];
gen_keys [] Empty = [];
gen_keys ((k, t) : kts) Empty = k : gen_keys kts t;
gen_keys kts (Branch c l k v r) = gen_keys ((k, r) : kts) l;

keysa :: forall a b. Rbta a b -> [a];
keysa = gen_keys [];

keys :: forall a b. (Linorder a) => Rbt a b -> [a];
keys x = keysa (impl_of x);

col_list :: Rbt Nat (Rbt Nat ()) -> Nat -> [Nat];
col_list c y = (case lookup c y of {
                 Nothing -> [];
                 Just a -> keys a;
               });

lookup_int :: [(Nat, Int)] -> Nat -> Int;
lookup_int [] x = zero_int;
lookup_int ((y, a) : ys) x =
  (if less_nat y x then lookup_int ys x
    else (if equal_nat y x then a else zero_int));

coeff :: Linear_poly -> Nat -> Rat;
coeff (LP_Int r) x =
  let {
    a = lookup_int (snd (int_row_rep r)) x;
  } in (if equal_int a zero_int then zero_rat
         else fract a (fst (int_row_rep r)));

rhs :: (Nat, Linear_poly) -> Linear_poly;
rhs (l, r) = r;

rhs_eq_val ::
  forall a.
    (Minus a, Plus a, Zero a,
      ScaleRat a) => Mapping Nat a -> Nat -> a -> (Nat, Linear_poly) -> a;
rhs_eq_val v x_i c e =
  let {
    x_j = lhs e;
    a_i_j = coeff (rhs e) x_i;
  } in plus (map2fun v x_j) (scaleRat a_i_j (minus c (map2fun v x_i)));

rbt_comp_ins ::
  forall a b.
    (a -> a -> Ordera) -> (a -> b -> b -> b) -> a -> b -> Rbta a b -> Rbta a b;
rbt_comp_ins c f k v Empty = Branch R Empty k v Empty;
rbt_comp_ins c f k v (Branch B l x y r) =
  (case c k x of {
    Eqa -> Branch B l x (f k y v) r;
    Lt -> balance (rbt_comp_ins c f k v l) x y r;
    Gt -> balance l x y (rbt_comp_ins c f k v r);
  });
rbt_comp_ins c f k v (Branch R l x y r) =
  (case c k x of {
    Eqa -> Branch R l x (f k y v) r;
    Lt -> Branch R (rbt_comp_ins c f k v l) x y r;
    Gt -> Branch R l x y (rbt_comp_ins c f k v r);
  });

rbt_comp_insert_with_key ::
  forall a b.
    (a -> a -> Ordera) -> (a -> b -> b -> b) -> a -> b -> Rbta a b -> Rbta a b;
rbt_comp_insert_with_key c f k v t = paint B (rbt_comp_ins c f k v t);

rbt_comp_insert ::
  forall a b. (a -> a -> Ordera) -> a -> b -> Rbta a b -> Rbta a b;
rbt_comp_insert c = rbt_comp_insert_with_key c (\ _ _ nv -> nv);

insertc ::
  forall a b. (Ccompare a) => a -> b -> Mapping_rbt a b -> Mapping_rbt a b;
insertc xc xd xe =
  Mapping_RBTa (rbt_comp_insert (the ccompare) xc xd (impl_ofb xe));

update :: forall a b. (Eq a) => a -> b -> [(a, b)] -> [(a, b)];
update k v [] = [(k, v)];
update k v (p : ps) = (if fst p == k then (k, v) : ps else p : update k v ps);

updatea :: forall a b. (Eq a) => a -> b -> Alist a b -> Alist a b;
updatea xc xd xe = Alist (update xc xd (impl_ofa xe));

fun_upd :: forall a b. (Eq a) => (a -> b) -> a -> b -> a -> b;
fun_upd f a b = (\ x -> (if x == a then b else f x));

updateb ::
  forall a b. (Ccompare a, Eq a) => a -> b -> Mapping a b -> Mapping a b;
updateb k v (RBT_Mapping t) =
  (case (ccompare :: Maybe (a -> a -> Ordera)) of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "update RBT_Mapping: ccompare = None"
        (\ _ -> updateb k v (RBT_Mapping t));
    Just _ -> RBT_Mapping (insertc k v t);
  });
updateb k v (Assoc_List_Mapping al) = Assoc_List_Mapping (updatea k v al);
updateb k v (Mapping m) = Mapping (fun_upd m k (Just v));

nss_update ::
  forall a b.
    (Eq a, Lrv a) => Nat -> a -> New_simplex_state b a -> New_simplex_state b a;
nss_update x c r =
  let {
    ti = nss_ti r;
    v = nss_v r;
    es = map (\ p -> the (lookup (ti_rows ti) p)) (col_list (ti_col ti) x);
    va = updateb x c
           (foldl (\ va e -> updateb (lhs e) (rhs_eq_val v x c e) va) v es);
    oob = fold (oob_refresh ti (nss_bil r) (nss_biu r) va) (x : map lhs es)
            (nss_oob r);
  } in New_Simplex_State ti oob (nss_bil r) (nss_biu r) va (nss_u r) (nss_uc r);

n_update ::
  forall b a. (Eq b, Lrv b) => Nat -> b -> New_state a b -> New_state a b;
n_update xc xd xe = Abs_new_state (nss_update xc xd (rep_new_state xe));

update_code :: forall a b. (Eq a, Lrv a) => Nat -> a -> State b a -> State b a;
update_code x c (State_Indexed n) = State_Indexed (n_update x c n);

nss_pivot_guard :: forall a b. Nat -> Nat -> New_simplex_state a b -> Bool;
nss_pivot_guard x_i x_j r =
  not (is_none (lookup (ti_lpos (nss_ti r)) x_i)) &&
    is_none (lookup (ti_lpos (nss_ti r)) x_j) &&
      not (is_none (lookupb (nss_v r) x_j));

n_pivot_guard ::
  forall a b. (Zero b, Linorder b) => Nat -> Nat -> New_state a b -> Bool;
n_pivot_guard x_i x_j n = nss_pivot_guard x_i x_j (rep_new_state n);

gcd_step :: Int -> Int -> Int;
gcd_step g c = (if equal_int g one_int then one_int else gcd_int g c);

cons_nz_g ::
  Nat -> Int -> Int -> (Int -> ([(Nat, Int)], Int)) -> ([(Nat, Int)], Int);
cons_nz_g x c g f =
  (if equal_int c zero_int then f g else (case f (gcd_step g c) of {
   (r, a) -> ((x, c) : r, a);
 }));

int_row_map_g ::
  (Nat -> Int -> Int) -> Int -> [(Nat, Int)] -> ([(Nat, Int)], Int);
int_row_map_g f g [] = ([], g);
int_row_map_g f g ((x, a) : xs) =
  cons_nz_g x (f x a) g (\ ga -> int_row_map_g f ga xs);

int_row_subst_g ::
  Nat ->
    Int -> Int -> Int -> [(Nat, Int)] -> [(Nat, Int)] -> ([(Nat, Int)], Int);
int_row_subst_g v e av g [] ys =
  int_row_map_g
    (\ y a ->
      minus_int (times_int e a)
        (if equal_nat y v then times_int e av else zero_int))
    g ys;
int_row_subst_g v e av g (va : vb) [] =
  int_row_map_g
    (\ x b ->
      minus_int (times_int av b)
        (if equal_nat x v then times_int e av else zero_int))
    g (va : vb);
int_row_subst_g v e av g ((x, b) : xs) ((y, a) : ys) =
  (if less_nat x y
    then cons_nz_g x
           (minus_int (times_int av b)
             (if equal_nat x v then times_int e av else zero_int))
           g (\ ga -> int_row_subst_g v e av ga xs ((y, a) : ys))
    else (if less_nat y x
           then cons_nz_g y
                  (minus_int (times_int e a)
                    (if equal_nat y v then times_int e av else zero_int))
                  g (\ ga -> int_row_subst_g v e av ga ((x, b) : xs) ys)
           else cons_nz_g x
                  (minus_int (plus_int (times_int e a) (times_int av b))
                    (if equal_nat y v then times_int e av else zero_int))
                  g (\ ga -> int_row_subst_g v e av ga xs ys)));

int_row_subst_var ::
  Nat -> (Int, [(Nat, Int)]) -> (Int, [(Nat, Int)]) -> (Int, [(Nat, Int)]);
int_row_subst_var v q p =
  let {
    av = lookup_int (snd p) v;
  } in (if equal_int av zero_int then p
         else let {
                de = times_int (fst p) (fst q);
              } in (case int_row_subst_g v (fst q) av de (snd q) (snd p) of {
                     (r, g) ->
                       (if equal_int g one_int then (de, r)
                         else (div_pos de g,
                                map (\ (x, a) -> (x, div_pos a g)) r));
                   }));

int_row_subst_var_row :: Nat -> Int_row -> Int_row -> Int_row;
int_row_subst_var_row xc xd xe =
  Abs_int_row (int_row_subst_var xc (int_row_rep xd) (int_row_rep xe));

subst_var :: Nat -> Linear_poly -> Linear_poly -> Linear_poly;
subst_var v (LP_Int q) (LP_Int p) = LP_Int (int_row_subst_var_row v q p);

subst_var_eq_code ::
  Nat -> Linear_poly -> (Nat, Linear_poly) -> (Nat, Linear_poly);
subst_var_eq_code v lp eq = (lhs eq, subst_var v lp (rhs eq));

gcd_entries :: Int -> [(Nat, Int)] -> Int;
gcd_entries g [] = g;
gcd_entries g ((x, a) : xs) =
  (if equal_int g one_int then one_int else gcd_entries (gcd_int g a) xs);

int_row_norm :: (Int, [(Nat, Int)]) -> (Int, [(Nat, Int)]);
int_row_norm r =
  let {
    g = gcd_entries (fst r) (snd r);
  } in (if equal_int g one_int then r
         else (div_pos (fst r) g, map (\ (x, a) -> (x, div_pos a g)) (snd r)));

int_row_scale_raw :: Rat -> (Int, [(Nat, Int)]) -> (Int, [(Nat, Int)]);
int_row_scale_raw c r =
  (if equal_int (fst (quotient_of c)) zero_int then (one_int, [])
    else int_row_norm
           (times_int (snd (quotient_of c)) (fst r),
             map (\ (x, a) -> (x, times_int (fst (quotient_of c)) a)) (snd r)));

int_row_scale :: Rat -> Int_row -> Int_row;
int_row_scale xb xc = Abs_int_row (int_row_scale_raw xb (int_row_rep xc));

scaleRat_linear_poly :: Rat -> Linear_poly -> Linear_poly;
scaleRat_linear_poly c (LP_Int p) = LP_Int (int_row_scale c p);

uminus_linear_poly :: Linear_poly -> Linear_poly;
uminus_linear_poly lp = scaleRat_linear_poly (uminus_rat one_rat) lp;

int_row_map :: (Nat -> Int -> Int) -> [(Nat, Int)] -> [(Nat, Int)];
int_row_map f [] = [];
int_row_map f ((x, a) : xs) =
  let {
    c = f x a;
  } in (if equal_int c zero_int then int_row_map f xs
         else (x, c) : int_row_map f xs);

cons_nz :: Nat -> Int -> [(Nat, Int)] -> [(Nat, Int)];
cons_nz x c r = (if equal_int c zero_int then r else (x, c) : r);

int_row_comb :: Int -> Int -> [(Nat, Int)] -> [(Nat, Int)] -> [(Nat, Int)];
int_row_comb e av [] ys = int_row_map (\ _ -> times_int e) ys;
int_row_comb e av (v : va) [] = int_row_map (\ _ -> times_int av) (v : va);
int_row_comb e av ((x, b) : xs) ((y, a) : ys) =
  (if less_nat x y
    then cons_nz x (times_int av b) (int_row_comb e av xs ((y, a) : ys))
    else (if less_nat y x
           then cons_nz y (times_int e a) (int_row_comb e av ((x, b) : xs) ys)
           else cons_nz x (plus_int (times_int e a) (times_int av b))
                  (int_row_comb e av xs ys)));

int_row_add_raw ::
  (Int, [(Nat, Int)]) -> (Int, [(Nat, Int)]) -> (Int, [(Nat, Int)]);
int_row_add_raw p q =
  let {
    d = fst p;
    e = fst q;
    g = gcd_int d e;
    m1 = div_pos e g;
    m2 = div_pos d g;
  } in int_row_norm (times_int d m1, int_row_comb m1 m2 (snd q) (snd p));

int_row_plus :: Int_row -> Int_row -> Int_row;
int_row_plus xb xc =
  Abs_int_row (int_row_add_raw (int_row_rep xb) (int_row_rep xc));

plus_linear_poly :: Linear_poly -> Linear_poly -> Linear_poly;
plus_linear_poly (LP_Int p) (LP_Int q) = LP_Int (int_row_plus p q);

minus_linear_poly :: Linear_poly -> Linear_poly -> Linear_poly;
minus_linear_poly lp1 lp2 = plus_linear_poly lp1 (uminus_linear_poly lp2);

int_row_var :: Nat -> Int_row;
int_row_var xa = Abs_int_row (one_int, [(xa, one_int)]);

var :: Nat -> Linear_poly;
var x = LP_Int (int_row_var x);

pivot_eq :: (Nat, Linear_poly) -> Nat -> (Nat, Linear_poly);
pivot_eq e y =
  let {
    cy = coeff (rhs e) y;
  } in (y, plus_linear_poly
             (scaleRat_linear_poly (divide_rat (uminus_rat one_rat) cy)
               (minus_linear_poly (rhs e) (scaleRat_linear_poly cy (var y))))
             (scaleRat_linear_poly (divide_rat one_rat cy) (var (lhs e))));

pivot_tableau_code ::
  Nat -> Nat -> [(Nat, Linear_poly)] -> [(Nat, Linear_poly)];
pivot_tableau_code x_i x_j t =
  let {
    eq = eq_for_lvar_code t x_i;
    eqa = pivot_eq eq x_j;
  } in map (\ e ->
             (if equal_nat (lhs e) (lhs eq) then eqa
               else subst_var_eq_code x_j (rhs eqa) e))
         t;

set_diff_sorted_list :: forall a. (Linorder a) => [a] -> [a] -> [a];
set_diff_sorted_list (x : xs) (y : ys) =
  (if less x y then x : set_diff_sorted_list xs (y : ys)
    else (if less y x then set_diff_sorted_list (x : xs) ys
           else set_diff_sorted_list xs ys));
set_diff_sorted_list [] ys = [];
set_diff_sorted_list (v : va) [] = v : va;

vars_list :: Linear_poly -> [Nat];
vars_list (LP_Int r) = map fst (snd (int_row_rep r));

col_del :: Nat -> Nat -> Rbt Nat (Rbt Nat ()) -> Rbt Nat (Rbt Nat ());
col_del p y c = (case lookup c y of {
                  Nothing -> c;
                  Just s -> let {
                              sa = delete p s;
                            } in Prelude.seq sa (insert y sa c);
                });

empty :: forall a b. (Linorder a) => Rbt a b;
empty = RBT Empty;

col_add :: Nat -> Nat -> Rbt Nat (Rbt Nat ()) -> Rbt Nat (Rbt Nat ());
col_add p y c = let {
                  s = insert p () (case lookup c y of {
                                    Nothing -> empty;
                                    Just s -> s;
                                  });
                } in Prelude.seq s (insert y s c);

replace_row :: Nat -> (Nat, Linear_poly) -> Tidx -> Tidx;
replace_row q e ti =
  let {
    ea = the (lookup (ti_rows ti) q);
    old = vars_list (rhs ea);
    new = vars_list (rhs e);
    c1 = fold (col_del q) (set_diff_sorted_list old new) (ti_col ti);
    a = fold (col_add q) (set_diff_sorted_list new old) c1;
  } in TIdx (insert q e (ti_rows ti)) (ti_lpos ti) a;

replace_rows ::
  ((Nat, Linear_poly) -> (Nat, Linear_poly)) -> Tidx -> [Nat] -> Tidx;
replace_rows g ti qs =
  foldl (\ tia q -> replace_row q (g (the (lookup (ti_rows tia) q))) tia) ti qs;

ti_pivot :: Nat -> Nat -> Tidx -> Tidx;
ti_pivot x_i x_j ti =
  (case lookup (ti_lpos ti) x_i of {
    Nothing -> ti;
    Just p ->
      let {
        e = the (lookup (ti_rows ti) p);
        ea = pivot_eq e x_j;
        ti1 = replace_row p ea ti;
        ti2 = TIdx (ti_rows ti1) (insert x_j p (delete x_i (ti_lpos ti1)))
                (ti_col ti1);
        a = filter (\ q -> not (equal_nat q p)) (col_list (ti_col ti) x_j);
      } in replace_rows (subst_var_eq_code x_j (rhs ea)) ti2 a;
  });

nss_pivot ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => Nat ->
                       Nat -> New_simplex_state a b -> New_simplex_state a b;
nss_pivot x_i x_j r =
  (if nss_pivot_guard x_i x_j r
    then let {
           ti = ti_pivot x_i x_j (nss_ti r);
         } in New_Simplex_State ti
                (fold (oob_refresh ti (nss_bil r) (nss_biu r) (nss_v r))
                  [x_i, x_j] (nss_oob r))
                (nss_bil r) (nss_biu r) (nss_v r) (nss_u r) (nss_uc r)
    else r);

n_pivot ::
  forall a b. (Eq b, Lrv b) => Nat -> Nat -> New_state a b -> New_state a b;
n_pivot xc xd xe = Abs_new_state (nss_pivot xc xd (rep_new_state xe));

b_i_u :: forall a b. (Zero b, Linorder b) => State a b -> Mapping Nat (a, b);
b_i_u (State_Indexed n) = nss_biu (rep_new_state n);

b_i_l :: forall a b. (Zero b, Linorder b) => State a b -> Mapping Nat (a, b);
b_i_l (State_Indexed n) = nss_bil (rep_new_state n);

u_c :: forall a b. (Zero b, Linorder b) => State a b -> Maybe [a];
u_c (State_Indexed n) = nss_uc (rep_new_state n);

remdups_rbt :: forall a. (Linorder a) => Rbt a () -> [a] -> [a] -> [a];
remdups_rbt t [] acc = acc;
remdups_rbt t (x : xs) acc =
  (case lookup t x of {
    Nothing -> remdups_rbt (insert x () t) xs (x : acc);
    Just _ -> remdups_rbt t xs acc;
  });

remdups_fast :: forall a. (Linorder a) => [a] -> [a];
remdups_fast xs = remdups_rbt empty (reverse xs) [];

nss_build_ok :: forall a. [(Nat, Linear_poly)] -> Mapping Nat a -> Bool;
nss_build_ok t v =
  equal_nat (size_list (remdups_fast (map lhs t))) (size_list t) &&
    all (\ x -> not (is_none (lookupb v x))) (map lhs t);

emptyd :: forall a b. (Ccompare a) => Mapping_rbt a b;
emptyd = Mapping_RBTa Empty;

emptya :: forall a b. Alist a b;
emptya = Alist [];

mapping_empty_choose :: forall a b. (Ccompare a) => Mapping a b;
mapping_empty_choose = (case (ccompare :: Maybe (a -> a -> Ordera)) of {
                         Nothing -> Assoc_List_Mapping emptya;
                         Just _ -> RBT_Mapping emptyd;
                       });

mapping_empty :: forall a b. (Ccompare a) => Mapping_impla -> Mapping a b;
mapping_empty Mapping_RBT = RBT_Mapping emptyd;
mapping_empty Mapping_Assoc_List = Assoc_List_Mapping emptya;
mapping_empty Mapping_Mapping = Mapping (\ _ -> Nothing);
mapping_empty Mapping_Choose = mapping_empty_choose;

rbt_bulkload :: forall a b. (Ord a) => [(a, b)] -> Rbta a b;
rbt_bulkload xs = foldr (\ (a, b) -> rbt_insert a b) xs Empty;

bulkload :: forall a b. (Linorder a) => [(a, b)] -> Rbt a b;
bulkload xa = RBT (rbt_bulkload xa);

ti_init :: [(Nat, Linear_poly)] -> Tidx;
ti_init t =
  let {
    nums = upt zero_nat (size_list t);
    ps = zip nums t;
  } in TIdx (bulkload ps) (bulkload (zip (map lhs t) nums))
         (fold (\ (p, e) -> fold (col_add p) (vars_list (rhs e))) ps empty);

nss_build ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => [(Nat, Linear_poly)] ->
                       Mapping Nat (a, b) ->
                         Mapping Nat (a, b) ->
                           Mapping Nat b ->
                             Bool -> Maybe [a] -> New_simplex_state a b;
nss_build t bil biu v u uc =
  (if nss_build_ok t v
    then let {
           ti = ti_init t;
         } in New_Simplex_State ti
                (fold (oob_refresh ti bil biu v . lhs) t empty) bil biu v u uc
    else New_Simplex_State (TIdx empty empty empty) empty
           (mapping_empty (of_phantom mapping_impl_nat))
           (mapping_empty (of_phantom mapping_impl_nat))
           (mapping_empty (of_phantom mapping_impl_nat)) False Nothing);

n_build ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => [(Nat, Linear_poly)] ->
                       Mapping Nat (a, b) ->
                         Mapping Nat (a, b) ->
                           Mapping Nat b -> Bool -> Maybe [a] -> New_state a b;
n_build xc xe xg xh xi xj = Abs_new_state (nss_build xc xe xg xh xi xj);

state ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => [(Nat, Linear_poly)] ->
                       Mapping Nat (a, b) ->
                         Mapping Nat (a, b) ->
                           Mapping Nat b -> Bool -> Maybe [a] -> State a b;
state t bil biu v u uc =
  (if nss_build_ok t v then State_Indexed (n_build t bil biu v u uc)
    else (error :: forall a. String -> (() -> a) -> a)
           "State: tableau with duplicate or unvaluated basic variables"
           (\ _ -> state t bil biu v u uc));

v :: forall a b. (Zero b, Linorder b) => State a b -> Mapping Nat b;
v (State_Indexed n) = nss_v (rep_new_state n);

u :: forall a b. (Zero b, Linorder b) => State a b -> Bool;
u (State_Indexed n) = nss_u (rep_new_state n);

t_update ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => [(Nat, Linear_poly)] -> State a b -> State a b;
t_update t s = state t (b_i_l s) (b_i_u s) (v s) (u s) (u_c s);

pivot_code :: forall a b. (Eq b, Lrv b) => Nat -> Nat -> State a b -> State a b;
pivot_code x_i x_j (State_Indexed n) =
  (if n_pivot_guard x_i x_j n then State_Indexed (n_pivot x_i x_j n)
    else t_update (pivot_tableau_code x_i x_j (t (State_Indexed n)))
           (State_Indexed n));

pivot_and_update_code ::
  forall a b. (Eq a, Lrv a) => Nat -> Nat -> a -> State b a -> State b a;
pivot_and_update_code x_i x_j c s = update_code x_i c (pivot_code x_i x_j s);

data Direction a b =
  Direction (b -> b -> Bool) (State a b -> Mapping Nat (a, b))
    (State a b -> Mapping Nat (a, b)) (State a b -> Nat -> Maybe b)
    (State a b -> Nat -> Maybe b) (State a b -> Nat -> a)
    (State a b -> Nat -> a)
    ((Mapping Nat (a, b) -> Mapping Nat (a, b)) -> State a b -> State a b)
    (Nat -> b -> Atom b) (Nat -> b -> Atom b) (Rat -> Rat -> Bool);

lt :: forall a b. (Linorder b) => Direction a b -> b -> b -> Bool;
lt (Direction x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) = x1;

ub :: forall a b. (Linorder b) => Direction a b -> State a b -> Nat -> Maybe b;
ub (Direction x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) = x5;

lb :: forall a b. (Linorder b) => Direction a b -> State a b -> Nat -> Maybe b;
lb (Direction x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) = x4;

ltub :: forall a b. (a -> b -> Bool) -> a -> Maybe b -> Bool;
ltub lt c b = (case b of {
                Nothing -> True;
                Just a -> lt c a;
              });

gtlb :: forall a b. (a -> b -> Bool) -> b -> Maybe a -> Bool;
gtlb lt c b = (case b of {
                Nothing -> True;
                Just ba -> lt ba c;
              });

reasable_entry ::
  forall a b. (Lrv b) => Direction a b -> State a b -> (Nat, Int) -> Bool;
reasable_entry dir s ya =
  (case ya of {
    (y, a) ->
      less_int zero_int a && ltub (lt dir) (map2fun (v s) y) (ub dir s y) ||
        less_int a zero_int && gtlb (lt dir) (map2fun (v s) y) (lb dir s y);
  });

ui :: forall a b. (Linorder b) => Direction a b -> State a b -> Nat -> a;
ui (Direction x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) = x7;

li :: forall a b. (Linorder b) => Direction a b -> State a b -> Nat -> a;
li (Direction x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) = x6;

membera :: forall a. (Eq a) => [a] -> a -> Bool;
membera [] y = False;
membera (x : xs) y = x == y || membera xs y;

remdups :: forall a. (Eq a) => [a] -> [a];
remdups [] = [];
remdups (x : xs) = (if membera xs x then remdups xs else x : remdups xs);

unsat_indices ::
  forall a b.
    (Eq a,
      Linorder b) => Direction a b ->
                       State a b -> [Nat] -> (Nat, Linear_poly) -> [a];
unsat_indices dir s vs eq =
  let {
    r = rhs eq;
    lia = li dir s;
    uia = ui dir s;
  } in remdups
         (lia (lhs eq) :
           map (\ x -> (if less_rat (coeff r x) zero_rat then lia x else uia x))
             vs);

data Sum a b = Inl a | Inr b;

find :: forall a. (a -> Bool) -> [a] -> Maybe a;
find uu [] = Nothing;
find p (x : xs) = (if p x then Just x else find p xs);

min_rvar_incdec_eq ::
  forall a b.
    (Eq a,
      Lrv b) => Direction a b -> State a b -> (Nat, Linear_poly) -> Sum [a] Nat;
min_rvar_incdec_eq dir s (x, LP_Int r) =
  (case find (reasable_entry dir s) (snd (int_row_rep r)) of {
    Nothing ->
      Inl (unsat_indices dir s (map fst (snd (int_row_rep r))) (x, LP_Int r));
    Just ya -> Inr (fst ya);
  });

nss_min_oob :: forall a b. New_simplex_state a b -> Maybe Nat;
nss_min_oob r = (case keys (nss_oob r) of {
                  [] -> Nothing;
                  x : _ -> Just x;
                });

n_min_oob :: forall a b. (Zero b, Linorder b) => New_state a b -> Maybe Nat;
n_min_oob n = nss_min_oob (rep_new_state n);

min_lvar_not_in_bounds ::
  forall a b. (Zero b, Linorder b) => State a b -> Maybe Nat;
min_lvar_not_in_bounds (State_Indexed n) = n_min_oob n;

nss_set_unsat ::
  forall a b. (Eq a) => [a] -> New_simplex_state a b -> New_simplex_state a b;
nss_set_unsat i r =
  New_Simplex_State (nss_ti r) (nss_oob r) (nss_bil r) (nss_biu r) (nss_v r)
    True (Just (remdups i));

n_set_unsat ::
  forall a b.
    (Eq a, Zero b, Linorder b) => [a] -> New_state a b -> New_state a b;
n_set_unsat xb xc = Abs_new_state (nss_set_unsat xb (rep_new_state xc));

set_unsat ::
  forall a b. (Eq a, Zero b, Linorder b) => [a] -> State a b -> State a b;
set_unsat i (State_Indexed n) = State_Indexed (n_set_unsat i n);

check_codea ::
  forall a b.
    (Eq a, Eq b, Lrv b) => Direction a b -> Nat -> State a b -> State a b;
check_codea dir x_i s =
  let {
    l_i = the (lb dir s x_i);
  } in (case min_rvar_incdec_eq dir s (eq_for_lvar_state s x_i) of {
         Inl i -> set_unsat i s;
         Inr x_j -> pivot_and_update_code x_i x_j l_i s;
       });

ltlb :: forall a b. (a -> b -> Bool) -> a -> Maybe b -> Bool;
ltlb lt c b = (case b of {
                Nothing -> False;
                Just a -> lt c a;
              });

lt_lbound :: forall a. (Linorder a) => a -> Maybe a -> Bool;
lt_lbound c b = ltlb less c b;

b_i_u_update ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => (Mapping Nat (a, b) -> Mapping Nat (a, b)) ->
                       State a b -> State a b;
b_i_u_update up s = state (t s) (b_i_l s) (up (b_i_u s)) (v s) (u s) (u_c s);

boundsu :: forall a b. (Zero b, Linorder b) => State a b -> Nat -> Maybe b;
boundsu s = map_option snd . lookupb (b_i_u s);

boundsl :: forall a b. (Zero b, Linorder b) => State a b -> Nat -> Maybe b;
boundsl s = map_option snd . lookupb (b_i_l s);

indexu :: forall a b. (Zero b, Linorder b) => State a b -> Nat -> a;
indexu s = (fst . the) . lookupb (b_i_u s);

indexl :: forall a b. (Zero b, Linorder b) => State a b -> Nat -> a;
indexl s = (fst . the) . lookupb (b_i_l s);

positive :: forall a b. (Zero b, Eq b, Linorder b) => Direction a b;
positive =
  Direction less b_i_l b_i_u boundsl boundsu indexl indexu b_i_u_update Leq Geq
    less_eq_rat;

b_i_l_update ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => (Mapping Nat (a, b) -> Mapping Nat (a, b)) ->
                       State a b -> State a b;
b_i_l_update up s = state (t s) (up (b_i_l s)) (b_i_u s) (v s) (u s) (u_c s);

negative :: forall a b. (Zero b, Eq b, Linorder b) => Direction a b;
negative =
  Direction (\ x y -> less y x) b_i_u b_i_l boundsu boundsl indexu indexl
    b_i_l_update Geq Leq (\ x y -> less_eq_rat y x);

check_code :: forall a b. (Eq a, Eq b, Lrv b) => State a b -> State a b;
check_code s =
  (if u s then s
    else (case min_lvar_not_in_bounds s of {
           Nothing -> s;
           Just x_i ->
             let {
               dir = (if lt_lbound (map2fun (v s) x_i) (boundsl s x_i)
                       then positive else negative);
             } in check_code (check_codea dir x_i s);
         }));

check_heur_code ::
  forall a b.
    (Eq a, Eq b,
      Lrv b) => (State a b -> Maybe Nat) ->
                  (Bool -> State a b -> Nat -> Maybe Nat) ->
                    Nat -> State a b -> State a b;
check_heur_code leave enter n s =
  (if equal_nat n zero_nat then check_code s
    else (if u s then s
           else (case leave s of {
                  Nothing -> check_code s;
                  Just x_i ->
                    let {
                      inc = lt_lbound (map2fun (v s) x_i) (boundsl s x_i);
                      dir = (if inc then positive else negative);
                      l_i = the (lb dir s x_i);
                    } in (case min_rvar_incdec_eq dir s
                                 (eq_for_lvar_state s x_i)
                           of {
                           Inl i -> set_unsat i s;
                           Inr x_j_0 ->
                             let {
                               x_j = (case enter inc s x_i of {
                                       Nothing -> x_j_0;
                                       Just x_j -> x_j;
                                     });
                             } in check_heur_code leave enter
                                    (minus_nat n one_nat)
                                    (pivot_and_update_code x_i x_j l_i s);
                         });
                })));

viol_amount :: forall a b. (Lrv b) => State a b -> Nat -> b;
viol_amount s x =
  let {
    va = map2fun (v s) x;
  } in (case boundsl s x of {
         Nothing -> (case boundsu s x of {
                      Nothing -> zero;
                      Just u -> (if less u va then minus va u else zero);
                    });
         Just l ->
           (if less va l then minus l va
             else (case boundsu s x of {
                    Nothing -> zero;
                    Just u -> (if less u va then minus va u else zero);
                  }));
       });

reasable_sign ::
  forall a b. (Lrv b) => Direction a b -> State a b -> (Nat, Int) -> Bool;
reasable_sign dir s ya =
  (case ya of {
    (y, a) ->
      less_int zero_int a && ltub (lt dir) (map2fun (v s) y) (ub dir s y) ||
        less_int a zero_int && gtlb (lt dir) (map2fun (v s) y) (lb dir s y);
  });

lp_signs :: Linear_poly -> [(Nat, Int)];
lp_signs (LP_Int r) = map (\ (x, a) -> (x, sgn_int a)) (snd (int_row_rep r));

enter_cands ::
  forall a b. (Lrv b) => Direction a b -> State a b -> Nat -> [Nat];
enter_cands dir s x_i =
  map_filter (\ x -> (if reasable_sign dir s x then Just (fst x) else Nothing))
    (lp_signs (rhs (eq_for_lvar_state s x_i)));

viol_lvars :: forall a b. (Lrv b) => State a b -> [Nat];
viol_lvars (State_Indexed n) = keys (nss_oob (rep_new_state n));

row_length :: forall a b. (Lrv b) => State a b -> Nat -> Nat;
row_length s x = size_list (vars_list (rhs (eq_for_lvar_state s x)));

col_count :: forall a b. (Zero b, Linorder b) => State a b -> Nat -> Nat;
col_count (State_Indexed n) y =
  size_list (col_list (ti_col (nss_ti (rep_new_state n))) y);

obs_of :: forall a. State a QDelta -> Simplex_obs;
obs_of s =
  Simplex_Obs (viol_lvars s) (viol_amount s) (row_length s) (col_count s)
    (\ inc -> enter_cands (if inc then positive else negative) s);

check_strat ::
  forall a. (Eq a) => Simplex_configuration -> State a QDelta -> State a QDelta;
check_strat cfg s =
  check_heur_code (\ sa -> heuristics_leave cfg (obs_of sa))
    (\ inc sa -> heuristics_enter cfg (obs_of sa) inc)
    (heuristics_budget cfg (t s)) s;

check_s_sel ::
  forall a.
    (Eq a) => Simplex_configuration ->
                State a QDelta -> (State a QDelta, Maybe [a]);
check_s_sel cfg s =
  let {
    sa = check_strat cfg s;
  } in (if u sa then (sa, Just (the (u_c sa))) else (sa, Nothing));

check_simplex_sel ::
  forall a.
    (Eq a) => Simplex_configuration ->
                Simplex_state a -> (Simplex_state a, Maybe [a]);
check_simplex_sel cfg (Simplex_State (cs, (asi_tv, s))) =
  (case check_s_sel cfg s of {
    (sa, a) -> (Simplex_State (cs, (asi_tv, sa)), a);
  });

list_map_to_fun ::
  forall a b. (Ccompare a, Eq a) => Mapping a [(a, b)] -> a -> [(a, b)];
list_map_to_fun m i = (case lookupb m i of {
                        Nothing -> [];
                        Just ias -> ias;
                      });

nss_upd_bound ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => Bool ->
                       a -> Nat ->
                              b -> New_simplex_state a b ->
                                     New_simplex_state a b;
nss_upd_bound upper i x c r =
  let {
    bil = (if upper then nss_bil r else updateb x (i, c) (nss_bil r));
    biu = (if upper then updateb x (i, c) (nss_biu r) else nss_biu r);
  } in New_Simplex_State (nss_ti r)
         (oob_refresh (nss_ti r) bil biu (nss_v r) x (nss_oob r)) bil biu
         (nss_v r) (nss_u r) (nss_uc r);

n_upd_bound ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => Bool -> a -> Nat -> b -> New_state a b -> New_state a b;
n_upd_bound xd xe xg xh xi =
  Abs_new_state (nss_upd_bound xd xe xg xh (rep_new_state xi));

n_is_lvar :: forall a b. (Zero b, Linorder b) => New_state a b -> Nat -> Bool;
n_is_lvar n x = not (is_none (lookup (ti_lpos (nss_ti (rep_new_state n))) x));

geub :: forall a. (Eq a) => (a -> a -> Bool) -> a -> Maybe a -> Bool;
geub lt c b = (case b of {
                Nothing -> False;
                Just ba -> lt ba c || ba == c;
              });

assert_bound_code ::
  forall a b. (Eq a, Eq b, Lrv b) => (a, Atom b) -> State a b -> State a b;
assert_bound_code (i, Leq x c) (State_Indexed n) =
  let {
    s = State_Indexed n;
  } in (if geub less c (boundsu s x) then s
         else let {
                sa = State_Indexed (n_upd_bound True i x c n);
              } in (if ltlb less c (boundsl s x)
                     then set_unsat [i, indexl s x] sa
                     else (if not (n_is_lvar n x) && less c (map2fun (v s) x)
                            then update_code x c sa else sa)));
assert_bound_code (i, Geq x c) (State_Indexed n) =
  let {
    s = State_Indexed n;
  } in (if geub (\ xa y -> less y xa) c (boundsl s x) then s
         else let {
                sa = State_Indexed (n_upd_bound False i x c n);
              } in (if ltlb (\ xa y -> less y xa) c (boundsu s x)
                     then set_unsat [i, indexu s x] sa
                     else (if not (n_is_lvar n x) && less (map2fun (v s) x) c
                            then update_code x c sa else sa)));

assert_s ::
  forall a b.
    (Eq a, Eq b, Lrv b) => (a, Atom b) -> State a b -> Sum [a] (State a b);
assert_s a s = let {
                 sa = assert_bound_code a s;
               } in (if u sa then Inl (the (u_c sa)) else Inr sa);

assert_all_s ::
  forall a b.
    (Eq a, Eq b, Lrv b) => [(a, Atom b)] -> State a b -> Sum [a] (State a b);
assert_all_s [] s = Inr s;
assert_all_s (a : asa) s = (case assert_s a s of {
                             Inl aa -> Inl aa;
                             Inr aa -> assert_all_s asa aa;
                           });

assert_simplex ::
  forall a.
    (Ccompare a, Eq a) => a -> Simplex_state a -> Sum [a] (Simplex_state a);
assert_simplex i (Simplex_State (cs, ((asi, (tv, ui)), s))) =
  (if membera ui i then Inl [i]
    else (case assert_all_s (list_map_to_fun asi i) s of {
           Inl a -> Inl a;
           Inr sa -> Inr (Simplex_State (cs, ((asi, (tv, ui)), sa)));
         }));

assert_all_simplex ::
  forall a.
    (Ccompare a, Eq a) => [a] -> Simplex_state a -> Sum [a] (Simplex_state a);
assert_all_simplex [] s = Inr s;
assert_all_simplex (ja : j) s = (case assert_simplex ja s of {
                                  Inl a -> Inl a;
                                  Inr a -> assert_all_simplex j a;
                                });

emptyb :: forall a b. (Ccompare a, Mapping_impl a) => Mapping a b;
emptyb = mapping_empty (of_phantom (mapping_impl :: Phantom a Mapping_impla));

create_map ::
  forall a b.
    (Ccompare a, Eq a, Mapping_impl a) => [(a, b)] -> Mapping a [(a, b)];
create_map [] = emptyb;
create_map ((i, a) : xs) = let {
                             m = create_map xs;
                           } in (case lookupb m i of {
                                  Nothing -> updateb i [(i, a)] m;
                                  Just ias -> updateb i ((i, a) : ias) m;
                                });

tla :: forall a. [a] -> [a];
tla [] = [];
tla (x21 : x22) = x22;

hda :: forall a. [a] -> a;
hda (x21 : x22) = x21;

max_var :: Linear_poly -> Nat;
max_var lp = let {
               vl = vars_list lp;
             } in (if null vl then zero_nat else foldl max (hda vl) (tla vl));

normalize_ns_constraint ::
  forall a. (Lrv a) => Ns_constraint a -> Ns_constraint a;
normalize_ns_constraint (LEQ_ns l r) =
  let {
    v = max_var l;
    c = coeff l v;
  } in (if equal_int (fst (quotient_of c)) zero_int then LEQ_ns l r
         else let {
                ic = inverse_rat c;
              } in (if less_rat c zero_rat
                     then GEQ_ns (scaleRat_linear_poly ic l) (scaleRat ic r)
                     else LEQ_ns (scaleRat_linear_poly ic l) (scaleRat ic r)));
normalize_ns_constraint (GEQ_ns l r) =
  let {
    v = max_var l;
    c = coeff l v;
  } in (if equal_int (fst (quotient_of c)) zero_int then GEQ_ns l r
         else let {
                ic = inverse_rat c;
              } in (if less_rat c zero_rat
                     then LEQ_ns (scaleRat_linear_poly ic l) (scaleRat ic r)
                     else GEQ_ns (scaleRat_linear_poly ic l) (scaleRat ic r)));

sum_list :: forall a. (Monoid_add a) => [a] -> a;
sum_list xs = foldr plus xs zero;

valuate :: forall a. (Rational_vector a) => Linear_poly -> (Nat -> a) -> a;
valuate p v = sum_list (map (\ (x, c) -> scaleRat c (v x)) (lp_entries p));

pivot_tableau_eq ::
  [(Nat, Linear_poly)] ->
    (Nat, Linear_poly) ->
      [(Nat, Linear_poly)] ->
        Nat ->
          ([(Nat, Linear_poly)], ((Nat, Linear_poly), [(Nat, Linear_poly)]));
pivot_tableau_eq t1 eq t2 x = let {
                                eqa = pivot_eq eq x;
                                m = map (subst_var_eq_code x (rhs eqa));
                              } in (m t1, (eqa, m t2));

list_member :: forall a. (a -> a -> Bool) -> [a] -> a -> Bool;
list_member equal [] y = False;
list_member equal (x : xs) y = equal x y || list_member equal xs y;

newtype Set_dlist a = Abs_dlist [a];

data Set a = Collect_set (a -> Bool) | DList_set (Set_dlist a)
  | RBT_set (Mapping_rbt a ()) | Set_Monad [a] | Complement (Set a);

list_of_dlist :: forall a. (Ceq a) => Set_dlist a -> [a];
list_of_dlist (Abs_dlist x) = x;

memberc :: forall a. (Ceq a) => Set_dlist a -> a -> Bool;
memberc xa = list_member (the ceq) (list_of_dlist xa);

memberb :: forall a. (Ccompare a) => Mapping_rbt a () -> a -> Bool;
memberb t x = lookupc t x == Just ();

member :: forall a. (Ceq a, Ccompare a) => a -> Set a -> Bool;
member x (Set_Monad xs) =
  (case ceq of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "member Set_Monad: ceq = None" (\ _ -> member x (Set_Monad xs));
    Just eq -> list_member eq xs x;
  });
member xa (Complement x) = not (member xa x);
member x (RBT_set rbt) = memberb rbt x;
member x (DList_set dxs) = memberc dxs x;
member x (Collect_set a) = a x;

preprocess_opt ::
  forall a.
    (Lrv a) => Set Nat ->
                 [(Nat, Linear_poly)] ->
                   [(Nat, Linear_poly)] ->
                     ([(Nat, Linear_poly)], Mapping Nat a -> Mapping Nat a);
preprocess_opt x t1 [] = (t1, id);
preprocess_opt xa t1 ((x, p) : t2) =
  (if not (member x xa)
    then (case preprocess_opt xa t1 t2 of {
           (t, tv) -> (t, (\ v -> updateb x (valuate p (map2fun v)) v) . tv);
         })
    else (case find (\ xb -> not (member xb xa)) (vars_list p) of {
           Nothing -> preprocess_opt xa ((x, p) : t1) t2;
           Just y ->
             (case pivot_tableau_eq t1 (x, p) t2 y of {
               (tt1, ((z, q), tt2)) ->
                 (case preprocess_opt xa tt1 tt2 of {
                   (t, tv) ->
                     (t, (\ v -> updateb z (valuate q (map2fun v)) v) . tv);
                 });
             });
         }));

atom_var :: forall a. Atom a -> Nat;
atom_var (Leq var a) = var;
atom_var (Geq var a) = var;

emptyc :: forall a. (Ceq a) => Set_dlist a;
emptyc = Abs_dlist [];

set_empty_choose :: forall a. (Ceq a, Ccompare a) => Set a;
set_empty_choose = (case (ccompare :: Maybe (a -> a -> Ordera)) of {
                     Nothing -> (case (ceq :: Maybe (a -> a -> Bool)) of {
                                  Nothing -> Set_Monad [];
                                  Just _ -> DList_set emptyc;
                                });
                     Just _ -> RBT_set emptyd;
                   });

set_empty :: forall a. (Ceq a, Ccompare a) => Set_impla -> Set a;
set_empty Set_Collect = Collect_set (\ _ -> False);
set_empty Set_DList = DList_set emptyc;
set_empty Set_RBT = RBT_set emptyd;
set_empty Set_Monada = Set_Monad [];
set_empty Set_Choose = set_empty_choose;

fun_upda :: forall a b. (a -> a -> Bool) -> (a -> b) -> a -> b -> a -> b;
fun_upda equal f aa b a = (if equal aa a then b else f a);

list_insert :: forall a. (a -> a -> Bool) -> a -> [a] -> [a];
list_insert equal x xs = (if list_member equal xs x then xs else x : xs);

insertb :: forall a. (Ceq a) => a -> Set_dlist a -> Set_dlist a;
insertb xb xc = Abs_dlist (list_insert (the ceq) xb (list_of_dlist xc));

rbt_comp_del :: forall a b. (a -> a -> Ordera) -> a -> Rbta a b -> Rbta a b;
rbt_comp_del c x Empty = Empty;
rbt_comp_del c x (Branch uu a y s b) =
  (case c x y of {
    Eqa -> combine a b;
    Lt -> rbt_comp_del_from_left c x a y s b;
    Gt -> rbt_comp_del_from_right c x a y s b;
  });

rbt_comp_del_from_left ::
  forall a b.
    (a -> a -> Ordera) -> a -> Rbta a b -> a -> b -> Rbta a b -> Rbta a b;
rbt_comp_del_from_left c x (Branch B lt z v rt) y s b =
  balance_left (rbt_comp_del c x (Branch B lt z v rt)) y s b;
rbt_comp_del_from_left c x Empty y s b =
  Branch R (rbt_comp_del c x Empty) y s b;
rbt_comp_del_from_left c x (Branch R va vb vc vd) y s b =
  Branch R (rbt_comp_del c x (Branch R va vb vc vd)) y s b;

rbt_comp_del_from_right ::
  forall a b.
    (a -> a -> Ordera) -> a -> Rbta a b -> a -> b -> Rbta a b -> Rbta a b;
rbt_comp_del_from_right c x a y s (Branch B lt z v rt) =
  balance_right a y s (rbt_comp_del c x (Branch B lt z v rt));
rbt_comp_del_from_right c x a y s Empty =
  Branch R a y s (rbt_comp_del c x Empty);
rbt_comp_del_from_right c x a y s (Branch R va vb vc vd) =
  Branch R a y s (rbt_comp_del c x (Branch R va vb vc vd));

rbt_comp_delete :: forall a b. (a -> a -> Ordera) -> a -> Rbta a b -> Rbta a b;
rbt_comp_delete c k t = paint B (rbt_comp_del c k t);

deletea :: forall a b. (Ccompare a) => a -> Mapping_rbt a b -> Mapping_rbt a b;
deletea xb xc = Mapping_RBTa (rbt_comp_delete (the ccompare) xb (impl_ofb xc));

list_remove1 :: forall a. (a -> a -> Bool) -> a -> [a] -> [a];
list_remove1 equal x [] = [];
list_remove1 equal x (y : xs) =
  (if equal x y then xs else y : list_remove1 equal x xs);

removea :: forall a. (Ceq a) => a -> Set_dlist a -> Set_dlist a;
removea xb xc = Abs_dlist (list_remove1 (the ceq) xb (list_of_dlist xc));

inserta :: forall a. (Ceq a, Ccompare a) => a -> Set a -> Set a;
inserta xa (Complement x) = Complement (remove xa x);
inserta x (RBT_set rbt) =
  (case (ccompare :: Maybe (a -> a -> Ordera)) of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "insert RBT_set: ccompare = None" (\ _ -> inserta x (RBT_set rbt));
    Just _ -> RBT_set (insertc x () rbt);
  });
inserta x (DList_set dxs) =
  (case (ceq :: Maybe (a -> a -> Bool)) of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "insert DList_set: ceq = None" (\ _ -> inserta x (DList_set dxs));
    Just _ -> DList_set (insertb x dxs);
  });
inserta x (Set_Monad xs) = Set_Monad (x : xs);
inserta x (Collect_set a) =
  (case ceq of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "insert Collect_set: ceq = None" (\ _ -> inserta x (Collect_set a));
    Just eq -> Collect_set (fun_upda eq a x True);
  });

remove :: forall a. (Ceq a, Ccompare a) => a -> Set a -> Set a;
remove x (Complement a) = Complement (inserta x a);
remove x (RBT_set rbt) =
  (case (ccompare :: Maybe (a -> a -> Ordera)) of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "remove RBT_set: ccompare = None" (\ _ -> remove x (RBT_set rbt));
    Just _ -> RBT_set (deletea x rbt);
  });
remove x (DList_set dxs) =
  (case (ceq :: Maybe (a -> a -> Bool)) of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "remove DList_set: ceq = None" (\ _ -> remove x (DList_set dxs));
    Just _ -> DList_set (removea x dxs);
  });
remove x (Collect_set a) =
  (case ceq of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a) "remove Collect: ceq = None"
        (\ _ -> remove x (Collect_set a));
    Just eq -> Collect_set (fun_upda eq a x False);
  });

set_aux :: forall a. (Ceq a, Ccompare a) => Set_impla -> [a] -> Set a;
set_aux Set_Monada = Set_Monad;
set_aux Set_Choose =
  (case (ccompare :: Maybe (a -> a -> Ordera)) of {
    Nothing -> (case (ceq :: Maybe (a -> a -> Bool)) of {
                 Nothing -> Set_Monad;
                 Just _ -> foldl (\ s x -> inserta x s) (DList_set emptyc);
               });
    Just _ -> foldl (\ s x -> inserta x s) (RBT_set emptyd);
  });
set_aux impl = foldl (\ s x -> inserta x s) (set_empty impl);

set :: forall a. (Ceq a, Ccompare a, Set_impl a) => [a] -> Set a;
set xs = set_aux (of_phantom (set_impl :: Phantom a Set_impla)) xs;

bot_set :: forall a. (Ceq a, Ccompare a, Set_impl a) => Set a;
bot_set = set_empty (of_phantom (set_impl :: Phantom a Set_impla));

foldc :: forall a b. (Ceq a) => (a -> b -> b) -> Set_dlist a -> b -> b;
foldc x xc = fold x (list_of_dlist xc);

folda :: forall a b c. (a -> b -> c -> c) -> Rbta a b -> c -> c;
folda f Empty x = x;
folda f (Branch c lt k v rt) x = folda f rt (f k v (folda f lt x));

foldb ::
  forall a b. (Ccompare a) => (a -> b -> b) -> Mapping_rbt a () -> b -> b;
foldb x xc = folda (\ a _ -> x a) (impl_ofb xc);

image ::
  forall a b.
    (Ceq a, Ccompare a, Ceq b, Ccompare b,
      Set_impl b) => (a -> b) -> Set a -> Set b;
image h (RBT_set rbt) =
  (case (ccompare :: Maybe (a -> a -> Ordera)) of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "image RBT_set: ccompare = None" (\ _ -> image h (RBT_set rbt));
    Just _ -> foldb (inserta . h) rbt bot_set;
  });
image g (DList_set dxs) =
  (case (ceq :: Maybe (a -> a -> Bool)) of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "image DList_set: ceq = None" (\ _ -> image g (DList_set dxs));
    Just _ -> foldc (inserta . g) dxs bot_set;
  });
image f (Complement (Complement b)) = image f b;
image f (Collect_set a) =
  (error :: forall a. String -> (() -> a) -> a) "image Collect_set"
    (\ _ -> image f (Collect_set a));
image f (Set_Monad xs) = Set_Monad (map f xs);

preprocess_part_2 ::
  forall a b c.
    (Ceq a, Ccompare a, Set_impl a, Ccompare b, Eq b,
      Lrv c) => [(a, Atom b)] ->
                  [(Nat, Linear_poly)] ->
                    ([(Nat, Linear_poly)], Mapping Nat c -> Mapping Nat c);
preprocess_part_2 asa t =
  preprocess_opt (image atom_var (image snd (set asa))) [] t;

newtype Poly_key = Poly_Key [(Integer, Rat)];

lp_ientries :: Linear_poly -> [(Integer, Rat)];
lp_ientries p = map (\ (x, a) -> (integer_of_nat x, a)) (lp_entries p);

qdelta_constraint_to_atom :: Ns_constraint QDelta -> Nat -> Atom QDelta;
qdelta_constraint_to_atom (LEQ_ns l r) v = Leq v r;
qdelta_constraint_to_atom (GEQ_ns l r) v = Geq v r;

is_monom :: Linear_poly -> Bool;
is_monom l = equal_nat (size_list (vars_list l)) one_nat;

linear_poly_to_eq :: Linear_poly -> Nat -> (Nat, Linear_poly);
linear_poly_to_eq p v = (v, p);

zero_satisfies :: forall a. (Lrv a) => Ns_constraint a -> Bool;
zero_satisfies (LEQ_ns l r) = less_eq zero r;
zero_satisfies (GEQ_ns l r) = less_eq r zero;

monom_var :: Linear_poly -> Nat;
monom_var l = max_var l;

monom_coeff :: Linear_poly -> Rat;
monom_coeff l = coeff l (monom_var l);

monom_to_atom :: Ns_constraint QDelta -> Atom QDelta;
monom_to_atom (LEQ_ns l r) =
  (if less_rat (monom_coeff l) zero_rat
    then Geq (monom_var l) (scaleRat_QDelta (inverse_rat (monom_coeff l)) r)
    else Leq (monom_var l) (scaleRat_QDelta (inverse_rat (monom_coeff l)) r));
monom_to_atom (GEQ_ns l r) =
  (if less_rat (monom_coeff l) zero_rat
    then Leq (monom_var l) (scaleRat_QDelta (inverse_rat (monom_coeff l)) r)
    else Geq (monom_var l) (scaleRat_QDelta (inverse_rat (monom_coeff l)) r));

poly :: forall a. Ns_constraint a -> Linear_poly;
poly (LEQ_ns p a) = p;
poly (GEQ_ns p a) = p;

comparator_list :: forall a. (a -> a -> Ordera) -> [a] -> [a] -> Ordera;
comparator_list comp_a [] [] = Eqa;
comparator_list comp_a [] (y : ya) = Lt;
comparator_list comp_a (x : xa) [] = Gt;
comparator_list comp_a (x : xa) (y : ya) =
  (case comp_a x y of {
    Eqa -> comparator_list comp_a xa ya;
    Lt -> Lt;
    Gt -> Gt;
  });

comparator_poly_key :: Poly_key -> Poly_key -> Ordera;
comparator_poly_key (Poly_Key x) (Poly_Key y) =
  comparator_list (comparator_prod comparator_of comparator_of) x y;

compare_poly_key :: Poly_key -> Poly_key -> Ordera;
compare_poly_key = comparator_poly_key;

less_eq_poly_key :: Poly_key -> Poly_key -> Bool;
less_eq_poly_key = le_of_comp compare_poly_key;

less_poly_key :: Poly_key -> Poly_key -> Bool;
less_poly_key = lt_of_comp compare_poly_key;

instance Ord Poly_key where {
  less_eq = less_eq_poly_key;
  less = less_poly_key;
};

instance Preorder Poly_key where {
};

instance Order Poly_key where {
};

instance Linorder Poly_key where {
};

preprocess_rbt ::
  forall a.
    [(a, Ns_constraint QDelta)] ->
      Nat ->
        (Nat, ([(Nat, Linear_poly)],
                ([(a, Atom QDelta)], (Rbt Poly_key Nat, [a]))));
preprocess_rbt [] v = (v, ([], ([], (empty, []))));
preprocess_rbt ((i, h) : t) v =
  (case preprocess_rbt t v of {
    (va, (ta, (a, (m, u)))) ->
      let {
        p = poly h;
      } in (if is_monom p then (va, (ta, ((i, monom_to_atom h) : a, (m, u))))
             else let {
                    k = lp_ientries p;
                  } in (if null k
                         then (if zero_satisfies h then (va, (ta, (a, (m, u))))
                                else (va, (ta, (a, (m, i : u)))))
                         else (case lookup m (Poly_Key k) of {
                                Nothing ->
                                  (plus_nat va one_nat,
                                    (linear_poly_to_eq p va : ta,
                                      ((i, qdelta_constraint_to_atom h va) : a,
(insert (Poly_Key k) va m, u))));
                                Just w ->
                                  (va, (ta,
 ((i, qdelta_constraint_to_atom h w) : a, (m, u))));
                              })));
  });

start_fresh_variable :: forall a. [(a, Ns_constraint QDelta)] -> Nat;
start_fresh_variable [] = zero_nat;
start_fresh_variable ((i, h) : t) =
  max (plus_nat (max_var (poly h)) one_nat) (start_fresh_variable t);

preprocess_part_1 ::
  forall a.
    [(a, Ns_constraint QDelta)] ->
      ([(Nat, Linear_poly)], ([(a, Atom QDelta)], [a]));
preprocess_part_1 l = let {
                        start = start_fresh_variable l;
                      } in (case preprocess_rbt l start of {
                             (_, (t, (asa, (_, ui)))) -> (t, (asa, ui));
                           });

preprocess ::
  forall a.
    (Ceq a, Ccompare a,
      Set_impl a) => [(a, Ns_constraint QDelta)] ->
                       ([(Nat, Linear_poly)],
                         ([(a, Atom QDelta)],
                           (Mapping Nat QDelta -> Mapping Nat QDelta, [a])));
preprocess l =
  (case preprocess_part_1 (map (map_prod id normalize_ns_constraint) l) of {
    (t, (asa, ui)) -> (case preprocess_part_2 asa t of {
                        (ta, tv) -> (ta, (asa, (tv, ui)));
                      });
  });

tabulate ::
  forall a b.
    (Ccompare a, Eq a, Mapping_impl a) => [a] -> (a -> b) -> Mapping a b;
tabulate xs f = fold (\ k -> updateb k (f k)) xs emptyb;

init_state ::
  forall a b. (Zero b, Eq b, Linorder b) => [(Nat, Linear_poly)] -> State a b;
init_state t =
  state t (mapping_empty (of_phantom mapping_impl_nat))
    (mapping_empty (of_phantom mapping_impl_nat))
    (tabulate (remdups_fast (map lhs t ++ concatMap (vars_list . rhs) t))
      (\ _ -> zero))
    False Nothing;

constraint_to_qdelta_constraint :: Constraint -> [Ns_constraint QDelta];
constraint_to_qdelta_constraint (LT l r) =
  [LEQ_ns l (QD r (uminus_rat one_rat))];
constraint_to_qdelta_constraint (GT l r) = [GEQ_ns l (QD r one_rat)];
constraint_to_qdelta_constraint (LEQ l r) = [LEQ_ns l (Q r)];
constraint_to_qdelta_constraint (GEQ l r) = [GEQ_ns l (Q r)];
constraint_to_qdelta_constraint (EQ l r) = [LEQ_ns l (Q r), GEQ_ns l (Q r)];

i_constraint_to_qdelta_constraint ::
  forall a. (a, Constraint) -> [(a, Ns_constraint QDelta)];
i_constraint_to_qdelta_constraint (i, c) =
  map (\ a -> (i, a)) (constraint_to_qdelta_constraint c);

to_ns :: forall a. [(a, Constraint)] -> [(a, Ns_constraint QDelta)];
to_ns l = concatMap i_constraint_to_qdelta_constraint l;

init_simplex ::
  forall a.
    (Ceq a, Ccompare a, Eq a, Mapping_impl a, Linorder a,
      Set_impl a) => [(a, Constraint)] -> Simplex_state a;
init_simplex cs =
  let {
    tons_cs = to_ns cs;
  } in Simplex_State
         (map snd tons_cs,
           (case preprocess tons_cs of {
             (t, (asa, (trans_v, ui))) ->
               ((create_map asa, (trans_v, remdups_fast ui)), init_state t);
           }));

index_of :: [Nat] -> [Nat] -> [Nat] -> [Eqd_index];
index_of ineqs sineqs eqs =
  map SIneq sineqs ++ map Ineqa eqs ++ map FIneq eqs ++ map Ineqa ineqs;

init_eq_finder_rat_sel ::
  Simplex_configuration ->
    [Constraint] -> Maybe (Simplex_state Eqd_index, ([Nat], ([Nat], [Nat])));
init_eq_finder_rat_sel cfg cs =
  (case init_constraints cs of {
    (ics, (ineqs, (sineqs, eqs))) ->
      let {
        s0 = init_simplex ics;
      } in (case assert_all_simplex (index_of ineqs sineqs eqs) s0 of {
             Inl _ -> Nothing;
             Inr s1 -> (case check_simplex_sel cfg s1 of {
                         (x, Nothing) -> Just (x, (ineqs, (sineqs, eqs)));
                         (_, Just _) -> Nothing;
                       });
           });
  });

newtype Simplex_checkpoint a = Simplex_Checkpoint
  (Mapping Nat (a, QDelta), Mapping Nat (a, QDelta));

checkpoint_s ::
  forall a b.
    (Zero b,
      Linorder b) => State a b -> (Mapping Nat (a, b), Mapping Nat (a, b));
checkpoint_s s = (b_i_l s, b_i_u s);

checkpoint_simplex :: forall a. Simplex_state a -> Simplex_checkpoint a;
checkpoint_simplex (Simplex_State (cs, (asi_tv, s))) =
  Simplex_Checkpoint (checkpoint_s s);

nss_backtrack ::
  forall a b.
    (Zero b, Eq b,
      Linorder b) => Mapping Nat (a, b) ->
                       Mapping Nat (a, b) ->
                         New_simplex_state a b -> New_simplex_state a b;
nss_backtrack bl bu r =
  let {
    ti = nss_ti r;
  } in New_Simplex_State ti
         (fold (oob_refresh ti bl bu (nss_v r)) (keys (ti_lpos ti)) empty) bl bu
         (nss_v r) False Nothing;

n_backtrack ::
  forall a b.
    (Eq b,
      Lrv b) => Mapping Nat (a, b) ->
                  Mapping Nat (a, b) -> New_state a b -> New_state a b;
n_backtrack xc xd xe = Abs_new_state (nss_backtrack xc xd (rep_new_state xe));

backtrack_s ::
  forall a b.
    (Eq b,
      Lrv b) => (Mapping Nat (a, b), Mapping Nat (a, b)) ->
                  State a b -> State a b;
backtrack_s (bl, bu) (State_Indexed n) = State_Indexed (n_backtrack bl bu n);

backtrack_simplex ::
  forall a. Simplex_checkpoint a -> Simplex_state a -> Simplex_state a;
backtrack_simplex (Simplex_Checkpoint c) (Simplex_State (cs, (asi_tv, s))) =
  Simplex_State (cs, (asi_tv, backtrack_s c s));

qdsnd :: QDelta -> Rat;
qdsnd (Q r) = zero_rat;
qdsnd (QD r d) = d;

qdfst :: QDelta -> Rat;
qdfst (Q r) = r;
qdfst (QD r d) = r;

delta_0 :: QDelta -> QDelta -> Rat;
delta_0 qd1 qd2 =
  let {
    c1 = qdfst qd1;
    c2 = qdfst qd2;
    k1 = qdsnd qd1;
    k2 = qdsnd qd2;
  } in (if less_rat c1 c2 && less_rat k2 k1
         then divide_rat (minus_rat c2 c1) (minus_rat k1 k2) else one_rat);

delta_0_val :: Ns_constraint QDelta -> (Nat -> QDelta) -> Rat;
delta_0_val (LEQ_ns lll rrr) vl = delta_0 (valuate lll vl) rrr;
delta_0_val (GEQ_ns lll rrr) vl = delta_0 rrr (valuate lll vl);

delta_0_val_min :: [Ns_constraint QDelta] -> (Nat -> QDelta) -> Rat;
delta_0_val_min [] vl = one_rat;
delta_0_val_min (h : t) vl = min (delta_0_val_min t vl) (delta_0_val h vl);

val :: QDelta -> Rat -> Rat;
val (Q r) delta = r;
val (QD r d) delta = plus_rat r (times_rat delta d);

from_ns :: Mapping Nat QDelta -> [Ns_constraint QDelta] -> Mapping Nat Rat;
from_ns vl cs =
  let {
    delta = delta_0_val_min cs (map2fun vl);
  } in tabulate (remdups_fast (concatMap vars_list (map poly cs)))
         (\ var -> val (map2fun vl var) delta);

solution_simplex :: forall a. Simplex_state a -> Nat -> Rat;
solution_simplex (Simplex_State (cs, ((asi, (tv, ui)), s))) =
  map2fun (from_ns (tv (v s)) cs);

projr :: forall a b. Sum a b -> b;
projr (Inr x2) = x2;

eq_finder_main_rat_sel ::
  Simplex_configuration ->
    Simplex_state Eqd_index -> [Nat] -> [Nat] -> ([Nat], ([Nat], Nat -> Rat));
eq_finder_main_rat_sel cfg s ineq eq =
  (if null ineq then (ineq, (eq, solution_simplex s))
    else let {
           cp = checkpoint_simplex s;
         } in (case (case assert_all_simplex (map TmpSIneq ineq) s of {
                      Inl c -> Inl (s, c);
                      Inr s1 ->
                        (case check_simplex_sel cfg s1 of {
                          (s2, Nothing) -> Inr (solution_simplex s2);
                          (s2, Just c) -> Inl (backtrack_simplex cp s2, c);
                        });
                    })
                of {
                Inl (s2, c) ->
                  let {
                    eqa = remdups_fast
                            (concatMap (\ a -> (case a of {
         Ineqa _ -> [];
         FIneq _ -> [];
         SIneq _ -> [];
         TmpSIneq i -> [i];
       }))
                              c);
                    s3 = projr (assert_all_simplex (map FIneq eqa) s2);
                    s4 = fst (check_simplex_sel cfg s3);
                    ineqa = filter (\ i -> not (membera eqa i)) ineq;
                  } in eq_finder_main_rat_sel cfg s4 ineqa (eqa ++ eq);
                Inr sol -> (ineq, (eq, sol));
              }));

eq_finder_rat_sel ::
  Simplex_configuration -> [Constraint] -> Maybe ([Nat], Nat -> Rat);
eq_finder_rat_sel cfg cs =
  (case init_eq_finder_rat_sel cfg cs of {
    Nothing -> Nothing;
    Just (s, (ineqs, (_, eqs))) ->
      Just (case eq_finder_main_rat_sel cfg s ineqs eqs of {
             (_, (a, b)) -> (a, b);
           });
  });

hom_ineq :: forall a. (Zero a) => Ineq a -> Ineq a;
hom_ineq c = Ineq (ineq_row c) False zero;

bromberger_split3 ::
  Simplex_configuration -> [Ineq Rat] -> ([Ineq Rat], ([Ineq Rat], Nat -> Rat));
bromberger_split3 cfg s =
  (case eq_finder_rat_sel cfg (map (ineq_to_constraint . hom_ineq) s) of {
    Nothing -> (s, ([], (\ _ -> zero_rat)));
    Just (eqs, v) ->
      let {
        e = bulkload (map (\ i -> (i, ())) eqs);
        iS = zip (upt zero_nat (size_list s)) s;
      } in (map_filter
              (\ x ->
                (if not (is_none (lookup e (fst x))) then Just (snd x)
                  else Nothing))
              iS,
             (map_filter
                (\ x ->
                  (if is_none (lookup e (fst x)) then Just (snd x)
                    else Nothing))
                iS,
               v));
  });

monom_bounds ::
  Linear_poly ->
    (Rat -> (Maybe Rat, Maybe Rat)) -> Maybe (Nat, (Maybe Rat, Maybe Rat));
monom_bounds p f =
  (if is_monom p then Just (monom_var p, f (monom_coeff p)) else Nothing);

le_bounds :: Rat -> Rat -> (Maybe Rat, Maybe Rat);
le_bounds a r =
  (if less_rat zero_rat a then (Nothing, Just (divide_rat r a))
    else (Just (divide_rat r a), Nothing));

ge_bounds :: Rat -> Rat -> (Maybe Rat, Maybe Rat);
ge_bounds a r =
  (if less_rat zero_rat a then (Just (divide_rat r a), Nothing)
    else (Nothing, Just (divide_rat r a)));

constraint_bounds :: Constraint -> Maybe (Nat, (Maybe Rat, Maybe Rat));
constraint_bounds (LEQ p r) = monom_bounds p (\ a -> le_bounds a r);
constraint_bounds (LT p r) = monom_bounds p (\ a -> le_bounds a r);
constraint_bounds (GEQ p r) = monom_bounds p (\ a -> ge_bounds a r);
constraint_bounds (GT p r) = monom_bounds p (\ a -> ge_bounds a r);
constraint_bounds (EQ p r) =
  monom_bounds p (\ a -> (Just (divide_rat r a), Just (divide_rat r a)));

comb_lo :: Maybe Rat -> Maybe Rat -> Maybe Rat;
comb_lo (Just a) (Just b) = Just (max a b);
comb_lo Nothing b = b;
comb_lo (Just v) Nothing = Just v;

comb_hi :: Maybe Rat -> Maybe Rat -> Maybe Rat;
comb_hi (Just a) (Just b) = Just (min a b);
comb_hi Nothing b = b;
comb_hi (Just v) Nothing = Just v;

add_bounds ::
  Constraint ->
    Mapping Nat (Maybe Rat, Maybe Rat) -> Mapping Nat (Maybe Rat, Maybe Rat);
add_bounds c m =
  (case constraint_bounds c of {
    Nothing -> m;
    Just (x, (lo, hi)) ->
      (case lookupb m x of {
        Nothing -> updateb x (lo, hi) m;
        Just (loa, hia) -> updateb x (comb_lo loa lo, comb_hi hia hi) m;
      });
  });

explicit_bounds :: [Constraint] -> Mapping Nat (Maybe Rat, Maybe Rat);
explicit_bounds cs =
  fold add_bounds cs (mapping_empty (of_phantom mapping_impl_nat));

bnds_ok :: Mapping Nat (Maybe Rat, Maybe Rat) -> Nat -> Bool;
bnds_ok m i = (case lookupb m i of {
                Nothing -> False;
                Just (Nothing, _) -> False;
                Just (Just _, Nothing) -> False;
                Just (Just _, Just _) -> True;
              });

data Bnb_problem =
  BnB_Problem [Constraint] [Nat] ((Nat -> Rat) -> Nat -> Rat)
    (Mapping Nat (Maybe Int, Maybe Int));

data Le_rel = Leq_Rel | Lt_Rel;

data Le_constraint a = Le_Constraint Le_rel Linear_poly a;

constraint_to_le_constraint :: Constraint -> [Le_constraint Rat];
constraint_to_le_constraint (LEQ l x) = [Le_Constraint Leq_Rel l x];
constraint_to_le_constraint (GEQ l x) =
  [Le_Constraint Leq_Rel (uminus_linear_poly l) (uminus_rat x)];
constraint_to_le_constraint (LT l x) = [Le_Constraint Lt_Rel l x];
constraint_to_le_constraint (GT l x) =
  [Le_Constraint Lt_Rel (uminus_linear_poly l) (uminus_rat x)];
constraint_to_le_constraint (EQ l x) =
  [Le_Constraint Leq_Rel l x,
    Le_Constraint Leq_Rel (uminus_linear_poly l) (uminus_rat x)];

lec_poly :: forall a. Le_constraint a -> Linear_poly;
lec_poly (Le_Constraint x1 x2 x3) = x2;

var_list :: [Constraint] -> [Nat];
var_list cs = let {
                lecs = concatMap constraint_to_le_constraint cs;
                polys = map lec_poly lecs;
              } in remdups_fast (concatMap vars_list polys);

newtype Int_vars = Abs_int_vars (Maybe ([Nat], Set Nat));

rep_int_vars :: Int_vars -> Maybe ([Nat], Set Nat);
rep_int_vars (Abs_int_vars x) = x;

all_int_vars :: Int_vars -> Bool;
all_int_vars xa = is_none (rep_int_vars xa);

of_int :: Int -> Rat;
of_int a = Frct (a, one_int);

int_back :: Int_vars -> (Nat -> Rat) -> Nat -> Rat;
int_back is w =
  (if all_int_vars is then (\ x -> of_int (floor_rat (w x))) else w);

ceiling :: forall a. (Floor_ceiling a) => a -> Int;
ceiling x = uminus_int (floor (uminus x));

int_vars_list :: Int_vars -> [Nat] -> [Nat];
int_vars_list xa = (\ vs -> (case rep_int_vars xa of {
                              Nothing -> vs;
                              Just (xs, _) -> xs;
                            }));

bounds_problem ::
  [Constraint] ->
    Int_vars -> Mapping Nat (Maybe Rat, Maybe Rat) -> Maybe Bnb_problem;
bounds_problem cs is m =
  let {
    xs = int_vars_list is (var_list cs);
  } in (if all (bnds_ok m) xs
         then Just (BnB_Problem cs xs (int_back is)
                     (tabulate xs
                       (\ i ->
                         (case lookupb m i of {
                           Nothing -> (Nothing, Nothing);
                           Just (lo, hi) ->
                             (map_option ceiling lo, map_option floor_rat hi);
                         }))))
         else Nothing);

explicit_problem :: [Constraint] -> Int_vars -> Maybe Bnb_problem;
explicit_problem cs is = bounds_problem cs is (explicit_bounds cs);

prod_list :: forall a. (Monoid_mult a) => [a] -> a;
prod_list xs = foldr times xs one;

scale_den :: Nat -> Vec Rat -> Int;
scale_den n h =
  prod_list (map (\ i -> snd (quotient_of (vec_index h i))) (upt zero_nat n));

bromberger_dir :: Nat -> (Nat -> Rat) -> Vec Rat;
bromberger_dir n v = let {
                       dsum = vec n v;
                     } in smult_vec (of_int (scale_den n dsum)) dsum;

rbt_set :: [Nat] -> Rbt Nat ();
rbt_set xs = bulkload (map (\ i -> (i, ())) xs);

sm_col_op :: Tidx -> Nat -> Linear_poly -> Tidx;
sm_col_op ti j w =
  replace_rows
    (\ e ->
      (lhs e,
        minus_linear_poly (rhs e) (scaleRat_linear_poly (coeff (rhs e) j) w)))
    ti (col_list (ti_col ti) j);

lp_to_vec :: Nat -> Linear_poly -> Vec Rat;
lp_to_vec n p = let {
                  m = bulkload (lp_entries p);
                } in vec n (\ k -> (case lookup m k of {
                                     Nothing -> zero_rat;
                                     Just a -> a;
                                   }));

int_row_zero :: Int_row;
int_row_zero = Abs_int_row (one_int, []);

zero_linear_poly :: Linear_poly;
zero_linear_poly = LP_Int int_row_zero;

sm_row :: Tidx -> Nat -> Linear_poly;
sm_row ti i = (case lookup (ti_rows ti) i of {
                Nothing -> zero_linear_poly;
                Just a -> rhs a;
              });

sm_tmult :: Tidx -> Linear_poly -> Linear_poly;
sm_tmult ti c =
  lp_of_list
    (concatMap
      (\ (i, a) ->
        map (\ (k, b) -> (k, times_rat a b)) (lp_entries (sm_row ti i)))
      (lp_entries c));

eu_N :: Nat -> [Nat] -> Vec Int -> [Nat];
eu_N n us g =
  remdups_fast
    (filter (\ j -> less_nat j n && not (equal_int (vec_index g j) zero_int))
      us);

arg_min_list :: forall a b. (Linorder b) => (a -> b) -> [a] -> a;
arg_min_list f [x] = x;
arg_min_list f (x : y : zs) = let {
                                m = arg_min_list f (y : zs);
                              } in (if less_eq (f x) (f m) then x else m);

eu_j0 :: Nat -> [Nat] -> Vec Int -> Nat;
eu_j0 n us g = arg_min_list (\ j -> abs_int (vec_index g j)) (eu_N n us g);

eu_q :: Nat -> [Nat] -> Vec Int -> Vec Int;
eu_q n us g =
  vec n (\ k ->
          (if membera (eu_N n us g) k && not (equal_nat k (eu_j0 n us g))
            then divide_int (vec_index g k) (vec_index g (eu_j0 n us g))
            else zero_int));

eu_next :: Nat -> [Nat] -> Vec Int -> Vec Int;
eu_next n us g =
  vec n (\ k ->
          minus_int (vec_index g k)
            (times_int (vec_index g (eu_j0 n us g))
              (vec_index (eu_q n us g) k)));

map_vec :: forall a b. (a -> b) -> Vec a -> Vec b;
map_vec f v = vec (dim_vec v) (\ i -> f (vec_index v i));

euclid_ops :: Nat -> [Nat] -> Vec Int -> [(Nat, Vec Rat)];
euclid_ops n us g =
  (if less_eq_nat (size_list (eu_N n us g)) one_nat then []
    else (eu_j0 n us g, map_vec of_int (eu_q n us g)) :
           euclid_ops n us (eu_next n us g));

reduce_row_ops :: Nat -> Set Nat -> [Nat] -> Vec Rat -> [(Nat, Vec Rat)];
reduce_row_ops n i us h =
  (case find (\ j ->
               less_nat j n &&
                 not (member j i) &&
                   not (equal_int (fst (quotient_of (vec_index h j))) zero_int))
          us
    of {
    Nothing ->
      euclid_ops n us
        (vec n
          (\ k ->
            floor_rat (times_rat (of_int (scale_den n h)) (vec_index h k))));
    Just j0 ->
      [(j0, vec n (\ k ->
                    (if membera us k && not (equal_nat k j0)
                      then divide_rat (vec_index h k) (vec_index h j0)
                      else zero_rat)))];
  });

int_row_monom :: Rat -> Nat -> Int_row;
int_row_monom xb xc =
  Abs_int_row
    (if equal_int (fst (quotient_of xb)) zero_int then (one_int, [])
      else (snd (quotient_of xb), [(xc, fst (quotient_of xb))]));

lp_monom :: Rat -> Nat -> Linear_poly;
lp_monom c x = LP_Int (int_row_monom c x);

sm_id :: Nat -> Tidx;
sm_id n = ti_init (map (\ i -> (i, lp_monom one_rat i)) (upt zero_nat n));

kr_trans_sparse :: Nat -> Set Nat -> [Ineq Rat] -> (Tidx, [Nat]);
kr_trans_sparse n i [] = (sm_id n, upt zero_nat n);
kr_trans_sparse n i (c : cs) =
  (case kr_trans_sparse n i cs of {
    (p, us) ->
      let {
        rc = poly_of_vec (ineq_row c);
        ops = reduce_row_ops n i us (lp_to_vec n (sm_tmult p rc));
        pa = foldl (\ m (j, w) -> sm_col_op m j (poly_of_vec w)) p ops;
        h = lp_to_vec n (sm_tmult pa rc);
      } in (pa, filter
                  (\ j ->
                    equal_int (fst (quotient_of (vec_index h j))) zero_int)
                  us);
  });

sm_mult :: Nat -> Tidx -> Vec Rat -> Vec Rat;
sm_mult n ti y =
  vec n (\ i ->
          sum_list
            (map (\ (k, b) -> times_rat b (vec_index y k))
              (lp_entries (sm_row ti i))));

newtype Semilattice_set a = Abs_semilattice_set (a -> a -> a);

semilattice_set_apply :: forall a. Semilattice_set a -> a -> a -> a;
semilattice_set_apply (Abs_semilattice_set x) = x;

is_empty :: forall a b. (Ccompare a) => Mapping_rbt a b -> Bool;
is_empty xa = (case impl_ofb xa of {
                Empty -> True;
                Branch _ _ _ _ _ -> False;
              });

rBT_Impl_fold1 :: forall a. (a -> a -> a) -> Rbta a () -> a;
rBT_Impl_fold1 f Empty = error "undefined";
rBT_Impl_fold1 f (Branch c Empty k v r) = folda (\ ka _ -> f ka) r k;
rBT_Impl_fold1 f (Branch ca (Branch c l ka va ra) k v r) =
  folda (\ kb _ -> f kb) r (f k (rBT_Impl_fold1 f (Branch c l ka va ra)));

fold1 :: forall a. (Ccompare a) => (a -> a -> a) -> Mapping_rbt a () -> a;
fold1 x xc = rBT_Impl_fold1 x (impl_ofb xc);

nulla :: forall a. (Ceq a) => Set_dlist a -> Bool;
nulla xa = null (list_of_dlist xa);

tl :: forall a. (Ceq a) => Set_dlist a -> Set_dlist a;
tl xa = Abs_dlist (tla (list_of_dlist xa));

hd :: forall a. (Ceq a) => Set_dlist a -> a;
hd xa = hda (list_of_dlist xa);

set_fold1 ::
  forall a. (Ceq a, Ccompare a, Lattice a) => Semilattice_set a -> Set a -> a;
set_fold1 f (RBT_set rbt) =
  (case (ccompare :: Maybe (a -> a -> Ordera)) of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "set_fold1 RBT_set: ccompare = None" (\ _ -> set_fold1 f (RBT_set rbt));
    Just _ ->
      (if is_empty rbt
        then (error :: forall a. String -> (() -> a) -> a)
               "set_fold1 RBT_set: empty set" (\ _ -> set_fold1 f (RBT_set rbt))
        else fold1 (semilattice_set_apply f) rbt);
  });
set_fold1 f (DList_set dxs) =
  (case (ceq :: Maybe (a -> a -> Bool)) of {
    Nothing ->
      (error :: forall a. String -> (() -> a) -> a)
        "set_fold1 DList_set: ceq = None" (\ _ -> set_fold1 f (DList_set dxs));
    Just _ ->
      (if nulla dxs
        then (error :: forall a. String -> (() -> a) -> a)
               "set_fold1 DList_set: empty set"
               (\ _ -> set_fold1 f (DList_set dxs))
        else foldc (semilattice_set_apply f) (tl dxs) (hd dxs));
  });
set_fold1 f (Set_Monad (x : xs)) = fold (semilattice_set_apply f) xs x;
set_fold1 f (Collect_set p) =
  (error :: forall a. String -> (() -> a) -> a) "set_fold1: Collect_set"
    (\ _ -> set_fold1 f (Collect_set p));
set_fold1 f (Complement a) =
  (error :: forall a. String -> (() -> a) -> a) "set_fold1: Complement"
    (\ _ -> set_fold1 f (Complement a));

max_sls :: forall a. (Linorder a) => Semilattice_set a;
max_sls = Abs_semilattice_set max;

maxa :: forall a. (Ceq a, Ccompare a, Lattice a, Linorder a) => Set a -> a;
maxa a = set_fold1 max_sls a;

constraints_max_var :: [Le_constraint Rat] -> Nat;
constraints_max_var cs = maxa (set (zero_nat : map (max_var . lec_poly) cs));

normalizea :: [Constraint] -> [Le_constraint Rat];
normalizea cs = concatMap constraint_to_le_constraint cs;

bromberger_dim :: [Constraint] -> Nat;
bromberger_dim cs = suc (constraints_max_var (normalizea cs));

vec_of_poly :: Linear_poly -> Nat -> Vec Rat;
vec_of_poly p n = vec n (coeff p);

equal_le_rel :: Le_rel -> Le_rel -> Bool;
equal_le_rel Leq_Rel Lt_Rel = False;
equal_le_rel Lt_Rel Leq_Rel = False;
equal_le_rel Lt_Rel Lt_Rel = True;
equal_le_rel Leq_Rel Leq_Rel = True;

lec_const :: forall a. Le_constraint a -> a;
lec_const (Le_Constraint x1 x2 x3) = x3;

lec_rel :: forall a. Le_constraint a -> Le_rel;
lec_rel (Le_Constraint x1 x2 x3) = x1;

le_to_ineq :: Nat -> Le_constraint Rat -> Ineq Rat;
le_to_ineq n c =
  Ineq (vec_of_poly (lec_poly c) n) (equal_le_rel (lec_rel c) Lt_Rel)
    (lec_const c);

bromberger_ineqs :: [Constraint] -> [Ineq Rat];
bromberger_ineqs cs = map (le_to_ineq (bromberger_dim cs)) (normalizea cs);

to_constr :: (Vec Rat, Rat) -> Constraint;
to_constr ab = LEQ (poly_of_vec (fst ab)) (snd ab);

rlb_val :: [(Vec Rat, Rat)] -> [(Nat, Rat)] -> Rat;
rlb_val bs c =
  let {
    m = size_list bs;
  } in divide_rat
         (uminus_rat
           (sum_list
             (map (\ (i, r) ->
                    (if less_nat i m then times_rat r (snd (nth bs i))
                      else zero_rat))
               c)))
         (sum_list
           (map (\ (i, a) -> (if less_nat i m then zero_rat else a)) c));

rlb_sys :: [(Vec Rat, Rat)] -> Vec Rat -> [(Vec Rat, Rat)];
rlb_sys bs d = map (\ ab -> (fst ab, zero_rat)) bs ++ [(d, uminus_rat one_rat)];

assert_bound_loop_code ::
  forall a b. (Eq a, Eq b, Lrv b) => [(a, Atom b)] -> State a b -> State a b;
assert_bound_loop_code ats s =
  foldl (\ sa a -> (if u sa then sa else assert_bound_code a sa)) s ats;

assert_all_state_sel ::
  forall a.
    (Eq a) => Simplex_configuration ->
                [(Nat, Linear_poly)] -> [(a, Atom QDelta)] -> State a QDelta;
assert_all_state_sel cfg t ats =
  check_strat cfg (assert_bound_loop_code ats (init_state t));

bound_conflict :: forall a b. (Zero b, Linorder b) => State a b -> Nat -> Bool;
bound_conflict s x = (case (boundsl s x, boundsu s x) of {
                       (Nothing, _) -> False;
                       (Just _, Nothing) -> False;
                       (Just l, Just u) -> less u l;
                     });

farkas_of_state_code ::
  forall a b.
    (Eq b,
      Lrv b) => (State a b -> Maybe Nat) -> [Nat] -> State a b -> [(a, Rat)];
farkas_of_state_code mlv xs s =
  (case find (bound_conflict s) xs of {
    Nothing ->
      (case mlv s of {
        Nothing -> [];
        Just x_i ->
          let {
            pos = lt_lbound (map2fun (v s) x_i) (boundsl s x_i);
            dir = (if pos then positive else negative);
            sg = (if pos then uminus_rat one_rat else one_rat);
            r = rhs (eq_for_lvar_state s x_i);
          } in (li dir s x_i, sg) :
                 map (\ x ->
                       let {
                         c = coeff r x;
                       } in ((if less_rat c zero_rat then li dir s x
                               else ui dir s x),
                              times_rat (uminus_rat sg) c))
                   (vars_list r);
      });
    Just x -> [(indexu s x, one_rat), (indexl s x, uminus_rat one_rat)];
  });

ns_constraint_const :: forall a. Ns_constraint a -> a;
ns_constraint_const (LEQ_ns p a) = a;
ns_constraint_const (GEQ_ns p a) = a;

farkas_unsat_index ::
  forall a b. (Eq a, Lrv b) => [(a, Ns_constraint b)] -> a -> [(a, Rat)];
farkas_unsat_index cs i =
  [(i, (if less (ns_constraint_const (the (map_of cs i))) zero then one_rat
         else uminus_rat one_rat))];

norm_factor :: Linear_poly -> Rat;
norm_factor l = inverse_rat (coeff l (max_var l));

ns_scale :: Linear_poly -> Rat;
ns_scale l =
  let {
    la = scaleRat_linear_poly (norm_factor l) l;
  } in times_rat (if is_monom la then inverse_rat (monom_coeff la) else one_rat)
         (norm_factor l);

farkas_ns_of_atoms ::
  forall a b. (Eq a) => [(a, Ns_constraint b)] -> [(a, Rat)] -> [(a, Rat)];
farkas_ns_of_atoms cs c =
  map (\ (i, r) -> (i, times_rat r (ns_scale (poly (the (map_of cs i)))))) c;

conflict_lvar_code :: forall a b. (Eq b, Lrv b) => State a b -> Maybe Nat;
conflict_lvar_code s =
  find (\ x ->
         let {
           e = eq_for_lvar_state s x;
           dir = (if lt_lbound (map2fun (v s) x) (boundsl s x) then positive
                   else negative);
         } in all (\ yc -> not (reasable_sign dir s yc)) (lp_signs (rhs e)))
    (viol_lvars s);

solve_exec_ns_farkas ::
  forall a.
    (Ceq a, Ccompare a, Eq a,
      Set_impl a) => Simplex_configuration ->
                       [(a, Ns_constraint QDelta)] ->
                         Sum [(a, Rat)] (Mapping Nat QDelta);
solve_exec_ns_farkas cfg cs =
  (case preprocess cs of {
    (t, (asa, (tv, []))) ->
      let {
        s = assert_all_state_sel cfg t asa;
      } in (if u s
             then Inl (farkas_ns_of_atoms cs
                        (farkas_of_state_code conflict_lvar_code
                          (map (atom_var . snd) asa) s))
             else Inr (tv (v s)));
    (_, (_, (_, i : _))) -> Inl (farkas_unsat_index cs i);
  });

simplex_index_farkas ::
  forall a.
    (Ceq a, Ccompare a, Eq a,
      Set_impl a) => Simplex_configuration ->
                       [(a, Constraint)] -> Sum [(a, Rat)] (Mapping Nat Rat);
simplex_index_farkas cfg cs = let {
                                csa = to_ns cs;
                              } in (case solve_exec_ns_farkas cfg csa of {
                                     Inl a -> Inl a;
                                     Inr v -> Inr (from_ns v (map snd csa));
                                   });

simplex_farkas ::
  Simplex_configuration -> [Constraint] -> Sum [(Nat, Rat)] (Mapping Nat Rat);
simplex_farkas cfg cs =
  simplex_index_farkas cfg (zip (upt zero_nat (size_list cs)) cs);

row_lower_bound ::
  Simplex_configuration -> [(Vec Rat, Rat)] -> Vec Rat -> Maybe Rat;
row_lower_bound cfg bs d =
  (case simplex_farkas cfg (map to_constr (rlb_sys bs d)) of {
    Inl c -> Just (rlb_val bs c);
    Inr _ -> Nothing;
  });

ineq_pair :: Ineq Rat -> (Vec Rat, Rat);
ineq_pair c = (ineq_row c, ineq_rhs c);

uminus_vec :: forall a. (Uminus a) => Vec a -> Vec a;
uminus_vec v = vec (dim_vec v) (\ i -> uminus (vec_index v i));

unit_vec :: forall a. (Zero_neq_one a) => Nat -> Nat -> Vec a;
unit_vec n i = vec n (\ j -> (if equal_nat j i then one else zero));

var_bounds ::
  Nat -> Simplex_configuration -> [Ineq Rat] -> Nat -> (Maybe Rat, Maybe Rat);
var_bounds n cfg b j =
  (row_lower_bound cfg (map ineq_pair b) (unit_vec n j),
    map_option uminus_rat
      (row_lower_bound cfg (map ineq_pair b) (uminus_vec (unit_vec n j))));

vec_of_list_impl :: forall a. [a] -> Vec_impl a;
vec_of_list_impl xa = Abs_vec_impl (size_list xa, IArray.of_list xa);

vec_of_list :: forall a. [a] -> Vec a;
vec_of_list v = Vec_impl (vec_of_list_impl v);

pb_dual :: Nat -> [Ineq Rat] -> [Constraint];
pb_dual n b =
  map (\ j ->
        EQ (poly_of_vec (vec_of_list (map (\ c -> vec_index (ineq_row c) j) b)))
          zero_rat)
    (upt zero_nat n) ++
    map (\ k -> GEQ (lp_monom one_rat k) one_rat) (upt zero_nat (size_list b));

assert_all_sel ::
  forall a.
    (Eq a) => Simplex_configuration ->
                [(Nat, Linear_poly)] ->
                  [(a, Atom QDelta)] -> Sum [a] (Mapping Nat QDelta);
assert_all_sel cfg t asa = let {
                             s = assert_all_state_sel cfg t asa;
                           } in (if u s then Inl (the (u_c s)) else Inr (v s));

solve_exec_ns_sel ::
  forall a.
    (Ceq a, Ccompare a, Eq a,
      Set_impl a) => Simplex_configuration ->
                       [(a, Ns_constraint QDelta)] ->
                         Sum [a] (Mapping Nat QDelta);
solve_exec_ns_sel cfg s =
  (case preprocess s of {
    (t, (asa, (trans_v, []))) -> (case assert_all_sel cfg t asa of {
                                   Inl a -> Inl a;
                                   Inr v -> Inr (trans_v v);
                                 });
    (_, (_, (_, i : _))) -> Inl [i];
  });

solve_exec_sel ::
  forall a.
    (Ceq a, Ccompare a, Eq a,
      Set_impl a) => Simplex_configuration ->
                       [(a, Constraint)] -> Sum [a] (Mapping Nat Rat);
solve_exec_sel cfg cs = let {
                          csa = to_ns cs;
                        } in (case solve_exec_ns_sel cfg csa of {
                               Inl a -> Inl a;
                               Inr v -> Inr (from_ns v (map snd csa));
                             });

simplex_index_sel ::
  forall a.
    (Ceq a, Ccompare a, Eq a,
      Set_impl a) => Simplex_configuration ->
                       [(a, Constraint)] -> Sum [a] (Mapping Nat Rat);
simplex_index_sel = solve_exec_sel;

simplex_sel ::
  Simplex_configuration -> [Constraint] -> Sum [Nat] (Mapping Nat Rat);
simplex_sel cfg cs =
  simplex_index_sel cfg (zip (upt zero_nat (size_list cs)) cs);

pb_lows :: Nat -> Simplex_configuration -> [Ineq Rat] -> [Maybe Rat];
pb_lows n cfg b =
  (case simplex_sel cfg (pb_dual n b) of {
    Inl _ -> map (\ c -> row_lower_bound cfg (map ineq_pair b) (ineq_row c)) b;
    Inr ym ->
      let {
        y = map2fun ym;
        ps = zip (upt zero_nat (size_list b)) b;
        tot = sum_list (map (\ (k, c) -> times_rat (y k) (ineq_rhs c)) ps);
      } in map (\ (p, c) ->
                 Just (divide_rat
                        (uminus_rat
                          (minus_rat tot (times_rat (y p) (ineq_rhs c))))
                        (y p)))
             ps;
  });

pb_full :: (Maybe Rat, Maybe Rat) -> Bool;
pb_full (Just uu, Just uv) = True;
pb_full (Nothing, va) = False;
pb_full (v, Nothing) = False;

pb_row :: Nat -> Ineq Rat -> ([(Nat, Rat)], Rat);
pb_row n c =
  (filter (\ (_, a) -> not (equal_int (fst (quotient_of a)) zero_int))
     (map (\ k -> (k, vec_index (ineq_row c) k)) (upt zero_nat n)),
    ineq_rhs c);

lookup_default :: forall a b. (Ccompare b, Eq b) => a -> Mapping b a -> b -> a;
lookup_default d m k = (case lookupb m k of {
                         Nothing -> d;
                         Just v -> v;
                       });

pb_get :: Mapping Nat (Maybe Rat, Maybe Rat) -> Nat -> (Maybe Rat, Maybe Rat);
pb_get a k = lookup_default (Nothing, Nothing) a k;

pb_min :: Maybe Rat -> Maybe Rat -> Maybe Rat;
pb_min Nothing y = y;
pb_min (Just v) Nothing = Just v;
pb_min (Just x) (Just y) = Just (min x y);

pb_max :: Maybe Rat -> Maybe Rat -> Maybe Rat;
pb_max Nothing y = y;
pb_max (Just v) Nothing = Just v;
pb_max (Just x) (Just y) = Just (max x y);

pb_row_step ::
  Mapping Nat (Maybe Rat, Maybe Rat) ->
    ([(Nat, Rat)], (Maybe Rat, Rat)) -> Mapping Nat (Maybe Rat, Maybe Rat);
pb_row_step a r =
  (case r of {
    (nz, (ml, u)) ->
      (case filter (\ (k, _) -> not (pb_full (pb_get a k))) nz of {
        [] -> a;
        [(k, c)] ->
          let {
            others = filter (\ (ka, _) -> not (equal_nat ka k)) nz;
            lo = (\ ka -> the (fst (pb_get a ka)));
            hi = (\ ka -> the (snd (pb_get a ka)));
            smin =
              sum_list
                (map (\ (ka, ca) ->
                       times_rat ca
                         (if less_rat zero_rat ca then lo ka else hi ka))
                  others);
            smax =
              sum_list
                (map (\ (ka, ca) ->
                       times_rat ca
                         (if less_rat zero_rat ca then hi ka else lo ka))
                  others);
            up = divide_rat (minus_rat u smin) c;
            lw = map_option (\ l -> divide_rat (minus_rat l smax) c) ml;
            nb = (if less_rat zero_rat c then (lw, Just up) else (Just up, lw));
            ol = pb_get a k;
          } in updateb k (pb_max (fst ol) (fst nb), pb_min (snd ol) (snd nb)) a;
        (_, _) : _ : _ -> a;
      });
  });

pb_nfull :: Nat -> Mapping Nat (Maybe Rat, Maybe Rat) -> Nat;
pb_nfull n a =
  size_list (filter (\ j -> pb_full (pb_get a j)) (upt zero_nat n));

pb_fix ::
  Nat ->
    Nat ->
      [([(Nat, Rat)], (Maybe Rat, Rat))] ->
        Mapping Nat (Maybe Rat, Maybe Rat) ->
          Mapping Nat (Maybe Rat, Maybe Rat);
pb_fix n k rws a =
  (if equal_nat k zero_nat then foldl pb_row_step a rws
    else let {
           aa = foldl pb_row_step a rws;
         } in (if equal_nat (pb_nfull n aa) (pb_nfull n a) then aa
                else pb_fix n (minus_nat k one_nat) rws aa));

prop_bounds ::
  Nat -> Simplex_configuration -> [Ineq Rat] -> Nat -> (Maybe Rat, Maybe Rat);
prop_bounds n cfg b =
  let {
    rws = map (\ (x, y) -> (fst (pb_row n x), (y, snd (pb_row n x))))
            (zip b (pb_lows n cfg b));
    fin = pb_fix n (suc n) rws (mapping_empty (of_phantom mapping_impl_nat));
  } in (\ j ->
         (if pb_full (pb_get fin j) then pb_get fin j
           else var_bounds n cfg b j));

uminus_set :: forall a. Set a -> Set a;
uminus_set (Complement b) = b;
uminus_set (Collect_set p) = Collect_set (\ x -> not (p x));
uminus_set a = Complement a;

top_set :: forall a. (Ceq a, Ccompare a, Set_impl a) => Set a;
top_set = uminus_set bot_set;

int_vars_set :: Int_vars -> Set Nat;
int_vars_set xa = (case rep_int_vars xa of {
                    Nothing -> top_set;
                    Just (_, s) -> s;
                  });

is_int_var :: Int_vars -> Nat -> Bool;
is_int_var xa = (\ x -> (case rep_int_vars xa of {
                          Nothing -> True;
                          Just (_, a) -> member x a;
                        }));

bromberger_problem_main ::
  Simplex_configuration -> [Constraint] -> Int_vars -> Bnb_problem;
bromberger_problem_main cfg cs is =
  (case explicit_problem cs is of {
    Nothing ->
      let {
        n = bromberger_dim cs;
        s = bromberger_ineqs cs;
        sp = bromberger_split3 cfg s;
        b = fst sp;
        u = fst (snd sp);
        p = fst (kr_trans_sparse n (int_vars_set is) b);
        bp = map (\ c -> (c, sm_tmult p (poly_of_vec (ineq_row c)))) b;
        ba = map (\ (c, pa) ->
                   Ineq (lp_to_vec n pa) (ineq_strict c) (ineq_rhs c))
               bp;
        or = rbt_set (concatMap (\ (_, pa) -> map fst (lp_entries pa)) bp);
        isa = filter (\ j -> is_int_var is j && not (is_none (lookup or j)))
                (upt zero_nat n);
        bnds = prop_bounds n cfg ba;
      } in BnB_Problem (map ineq_to_constraint ba) isa
             (bromberger_back_gen (sm_mult n p)
               (\ j -> is_int_var is j && is_none (lookup or j)) n u
               (bromberger_dir n (snd (snd sp))))
             (tabulate isa
               (\ j ->
                 (map_option ceiling (fst (bnds j)),
                   map_option floor_rat (snd (bnds j)))));
    Just p -> p;
  });

bromberger_problem ::
  Simplex_configuration ->
    Bool -> [Constraint] -> Int_vars -> Maybe Bnb_problem;
bromberger_problem cfg assert_sat cs is =
  (if assert_sat then Just (bromberger_problem_main cfg cs is)
    else (case simplex_sel cfg cs of {
           Inl _ -> Nothing;
           Inr _ -> Just (bromberger_problem_main cfg cs is);
         }));

find_index :: forall a. (a -> Bool) -> [a] -> Nat;
find_index uu [] = zero_nat;
find_index p (x : xs) =
  (if p x then zero_nat else plus_nat (find_index p xs) one_nat);

index :: forall a. (Eq a) => [a] -> a -> Nat;
index xs = (\ a -> find_index (\ x -> x == a) xs);

expand_valuation :: [Nat] -> (Nat -> Rat) -> Nat -> Rat;
expand_valuation vrs u =
  (\ x -> (if membera vrs x then u (index vrs x) else zero_rat));

compress_vars :: [Constraint] -> [Nat];
compress_vars cs = sort_key (\ x -> x) (var_list cs);

int_vars_of_list :: [Nat] -> Int_vars;
int_vars_of_list xa = Abs_int_vars (Just (remdups_fast xa, set xa));

all_Variables :: Int_vars;
all_Variables = Abs_int_vars Nothing;

compress_ints :: [Nat] -> Int_vars -> Int_vars;
compress_ints vrs is =
  (if all_int_vars is then all_Variables
    else int_vars_of_list
           (filter (\ j -> is_int_var is (nth vrs j))
             (upt zero_nat (size_list vrs))));

renvar_linearpoly :: Linear_poly -> [Nat] -> Linear_poly;
renvar_linearpoly p vrs =
  lp_of_list
    (filter (\ ic -> not (equal_int (fst (quotient_of (snd ic))) zero_int))
      (zip (upt zero_nat (size_list vrs)) (map (coeff p) vrs)));

renvar_constraint :: Constraint -> [Nat] -> Constraint;
renvar_constraint (LEQ l x) vrs = LEQ (renvar_linearpoly l vrs) x;
renvar_constraint (GEQ l x) vrs = GEQ (renvar_linearpoly l vrs) x;
renvar_constraint (LT l x) vrs = LT (renvar_linearpoly l vrs) x;
renvar_constraint (GT l x) vrs = GT (renvar_linearpoly l vrs) x;
renvar_constraint (EQ l x) vrs = EQ (renvar_linearpoly l vrs) x;

renvar_constraintlist :: [Constraint] -> [Nat] -> [Constraint];
renvar_constraintlist cs vrs = map (\ x -> renvar_constraint x vrs) cs;

bnb_ints :: Bnb_problem -> [Nat];
bnb_ints (BnB_Problem x1 x2 x3 x4) = x2;

bnb_hint :: Bnb_problem -> Mapping Nat (Maybe Int, Maybe Int);
bnb_hint (BnB_Problem x1 x2 x3 x4) = x4;

bnb_back :: Bnb_problem -> (Nat -> Rat) -> Nat -> Rat;
bnb_back (BnB_Problem x1 x2 x3 x4) = x3;

bnb_cs :: Bnb_problem -> [Constraint];
bnb_cs (BnB_Problem x1 x2 x3 x4) = x1;

bromberger_problem_compressed ::
  Simplex_configuration ->
    Bool -> [Constraint] -> Int_vars -> Maybe Bnb_problem;
bromberger_problem_compressed cfg assert_sat cs is =
  let {
    vrs = compress_vars cs;
  } in map_option
         (\ p ->
           BnB_Problem (bnb_cs p) (bnb_ints p)
             (expand_valuation vrs . bnb_back p) (bnb_hint p))
         (bromberger_problem cfg assert_sat (renvar_constraintlist cs vrs)
           (compress_ints vrs is));

newtype To_bnb_problem = Abs_to_bnb_problem
  (Bool -> [Constraint] -> Int_vars -> Maybe Bnb_problem);

bromberger_transform :: Simplex_configuration -> To_bnb_problem;
bromberger_transform xa = Abs_to_bnb_problem (bromberger_problem_compressed xa);

default_to_bnb_problem :: To_bnb_problem;
default_to_bnb_problem = bromberger_transform default_simplex_configuration;

instance Default To_bnb_problem where {
  defaulta = default_to_bnb_problem;
};

equal_poly_key :: Poly_key -> Poly_key -> Bool;
equal_poly_key (Poly_Key x) (Poly_Key ya) = x == ya;

instance Eq Poly_key where {
  a == b = equal_poly_key a b;
};

ccompare_poly_key :: Maybe (Poly_key -> Poly_key -> Ordera);
ccompare_poly_key = Just compare_poly_key;

instance Ccompare Poly_key where {
  ccompare = ccompare_poly_key;
};

data Annotated_lit a b c = Decided a | Propagated b c;

equal_annotated_lit ::
  forall a b c.
    (Eq a, Eq b, Eq c) => Annotated_lit a b c -> Annotated_lit a b c -> Bool;
equal_annotated_lit (Decided x1) (Propagated x21 x22) = False;
equal_annotated_lit (Propagated x21 x22) (Decided x1) = False;
equal_annotated_lit (Propagated x21 x22) (Propagated y21 y22) =
  x21 == y21 && x22 == y22;
equal_annotated_lit (Decided x1) (Decided y1) = x1 == y1;

instance (Eq a, Eq b, Eq c) => Eq (Annotated_lit a b c) where {
  a == b = equal_annotated_lit a b;
};

ceq_annotated_lit ::
  forall a b c.
    (Eq a, Eq b,
      Eq c) => Maybe (Annotated_lit a b c -> Annotated_lit a b c -> Bool);
ceq_annotated_lit = Just equal_annotated_lit;

instance (Eq a, Eq b, Eq c) => Ceq (Annotated_lit a b c) where {
  ceq = ceq_annotated_lit;
};

set_impl_annotated_lit :: forall a b c. Phantom (Annotated_lit a b c) Set_impla;
set_impl_annotated_lit = Phantom Set_DList;

instance Set_impl (Annotated_lit a b c) where {
  set_impl = set_impl_annotated_lit;
};

ccompare_annotated_lit ::
  forall a b c. Maybe (Annotated_lit a b c -> Annotated_lit a b c -> Ordera);
ccompare_annotated_lit = Nothing;

instance Ccompare (Annotated_lit a b c) where {
  ccompare = ccompare_annotated_lit;
};

newtype Sum_bot a b = Sumbot (Sum a b);

newtype Lpoly_impl b a = Abs_lpoly_impl (b, [(a, b)]);

newtype Lpoly a b = Lpoly_of (Lpoly_impl a b);

data Mia_formula a = Conj [Mia_formula a] | Disj [Mia_formula a]
  | Lit Bool Constraint | BVar Bool a;

data Krel = KLT | KGT | KLEQ | KGEQ | KEQ | KNEQ;

data Pbnd =
  PB Linear_poly Bool (Maybe (Rat, Bool)) (Maybe (Rat, Bool)) (Maybe Rat) [Rat];

data Kformula = KConj [Kformula] | KDisj [Kformula]
  | KLit Poly_key Linear_poly Bool Krel Rat | KBVar Bool Nat;

bind :: forall a b. Maybe a -> (a -> Maybe b) -> Maybe b;
bind Nothing f = Nothing;
bind (Just x) f = f x;

remove1 :: forall a. (Eq a) => a -> [a] -> [a];
remove1 x [] = [];
remove1 x (y : xs) = (if x == y then xs else y : remove1 x xs);

min_list :: forall a. (Ord a) => [a] -> a;
min_list (x : xs) = (case xs of {
                      [] -> x;
                      _ : _ -> min x (min_list xs);
                    });

partition :: forall a. (a -> Bool) -> [a] -> ([a], [a]);
partition p [] = ([], []);
partition p (x : xs) =
  (case partition p xs of {
    (yes, no) -> (if p x then (x : yes, no) else (yes, x : no));
  });

list_update :: forall a. [a] -> Nat -> a -> [a];
list_update [] i y = [];
list_update (x : xs) i y =
  (if equal_nat i zero_nat then y : xs
    else x : list_update xs (minus_nat i one_nat) y);

of_alist ::
  forall a b. (Ccompare a, Eq a, Mapping_impl a) => [(a, b)] -> Mapping a b;
of_alist xs = foldr (\ (a, b) -> updateb a b) xs emptyb;

apfst :: forall a b c. (a -> b) -> (a, c) -> (b, c);
apfst f (x, y) = (f x, y);

mf_true :: forall a. Mia_formula a;
mf_true = Conj [];

is_false_mf :: forall a. Mia_formula a -> Bool;
is_false_mf (Disj []) = True;
is_false_mf (Conj v) = False;
is_false_mf (Disj (va : vb)) = False;
is_false_mf (Lit v va) = False;
is_false_mf (BVar v va) = False;

mf_false :: forall a. Mia_formula a;
mf_false = Disj [];

conj_arg :: forall a. Mia_formula a -> [Mia_formula a];
conj_arg (Conj gs) = gs;
conj_arg (Disj v) = [Disj v];
conj_arg (Lit v va) = [Lit v va];
conj_arg (BVar v va) = [BVar v va];

mk_conj :: forall a. [Mia_formula a] -> Mia_formula a;
mk_conj fs =
  let {
    gs = concatMap conj_arg fs;
  } in (if any is_false_mf gs then mf_false else (case gs of {
           [] -> Conj gs;
           [g] -> g;
           _ : _ : _ -> Conj gs;
         }));

is_true_mf :: forall a. Mia_formula a -> Bool;
is_true_mf (Conj []) = True;
is_true_mf (Conj (va : vb)) = False;
is_true_mf (Disj v) = False;
is_true_mf (Lit v va) = False;
is_true_mf (BVar v va) = False;

disj_arg :: forall a. Mia_formula a -> [Mia_formula a];
disj_arg (Disj gs) = gs;
disj_arg (Conj v) = [Conj v];
disj_arg (Lit v va) = [Lit v va];
disj_arg (BVar v va) = [BVar v va];

mk_disj :: forall a. [Mia_formula a] -> Mia_formula a;
mk_disj fs =
  let {
    gs = concatMap disj_arg fs;
  } in (if any is_true_mf gs then mf_true else (case gs of {
         [] -> Disj gs;
         [g] -> g;
         _ : _ : _ -> Disj gs;
       }));

dvd :: forall a. (Eq a, Semidom_modulo a) => a -> a -> Bool;
dvd a b = modulo b a == zero;

int_poly :: Set Nat -> Linear_poly -> Bool;
int_poly i p =
  all (\ (x, a) -> member x i && equal_int (snd (quotient_of a)) one_int)
    (lp_entries p);

is_int_rat :: Rat -> Bool;
is_int_rat r = equal_int (snd (quotient_of r)) one_int;

round_ineq :: Constraint -> Constraint;
round_ineq (LT p c) = LEQ p (of_int (minus_int (ceiling c) one_int));
round_ineq (GT p c) = GEQ p (of_int (plus_int (floor_rat c) one_int));
round_ineq (LEQ p c) = LEQ p (of_int (floor_rat c));
round_ineq (GEQ p c) = GEQ p (of_int (ceiling c));
round_ineq (EQ p c) = EQ p c;

constraint_poly :: Constraint -> Linear_poly;
constraint_poly (LT p c) = p;
constraint_poly (GT p c) = p;
constraint_poly (LEQ p c) = p;
constraint_poly (GEQ p c) = p;
constraint_poly (EQ p c) = p;

negate_ineq :: Constraint -> Constraint;
negate_ineq (LT p c) = GEQ p c;
negate_ineq (GT p c) = LEQ p c;
negate_ineq (LEQ p c) = GT p c;
negate_ineq (GEQ p c) = LT p c;
negate_ineq (EQ p c) = EQ p c;

tighten_lit :: forall a. Set Nat -> Bool -> Constraint -> Mia_formula a;
tighten_lit i pol c =
  (case c of {
    LT _ _ ->
      let {
        ca = (if pol then c else negate_ineq c);
      } in Lit True
             (if int_poly i (constraint_poly c) then round_ineq ca else ca);
    GT _ _ ->
      let {
        ca = (if pol then c else negate_ineq c);
      } in Lit True
             (if int_poly i (constraint_poly c) then round_ineq ca else ca);
    LEQ _ _ ->
      let {
        ca = (if pol then c else negate_ineq c);
      } in Lit True
             (if int_poly i (constraint_poly c) then round_ineq ca else ca);
    GEQ _ _ ->
      let {
        ca = (if pol then c else negate_ineq c);
      } in Lit True
             (if int_poly i (constraint_poly c) then round_ineq ca else ca);
    EQ p r ->
      (if not (is_int_rat r) && int_poly i p
        then (if pol then mf_false else mf_true) else Lit pol c);
  });

tighten_mf :: forall a. Set Nat -> Mia_formula a -> Mia_formula a;
tighten_mf i (Conj fs) = mk_conj (map (tighten_mf i) fs);
tighten_mf i (Disj fs) = mk_disj (map (tighten_mf i) fs);
tighten_mf i (Lit pol c) = tighten_lit i pol c;
tighten_mf i (BVar pol b) = BVar pol b;

catch_error :: forall a b c. Sum_bot a b -> (a -> Sum_bot c b) -> Sum_bot c b;
catch_error (Sumbot a) f = (case a of {
                             Inl aa -> f aa;
                             Inr aa -> Sumbot (Inr aa);
                           });

var_lpoly_impl ::
  forall b a.
    (Linorder b, Comm_monoid_mult a, Zero_neq_one a) => b -> Lpoly_impl a b;
var_lpoly_impl xa = Abs_lpoly_impl (zero, [(xa, one)]);

var_l ::
  forall a b.
    (Linorder a, Comm_monoid_mult b, Zero_neq_one b) => a -> Lpoly b a;
var_l x = Lpoly_of (var_lpoly_impl x);

emit :: Pbnd -> [Constraint];
emit (PB p i lo hi eo ne) =
  (case eo of {
    Nothing ->
      (case lo of {
        Nothing -> [];
        Just (a, s) -> [(if s then GT p a else GEQ p a)];
      }) ++
        (case hi of {
          Nothing -> [];
          Just (a, s) -> [(if s then LT p a else LEQ p a)];
        });
    Just e -> [EQ p e];
  });

pb_lo :: Pbnd -> Maybe (Rat, Bool);
pb_lo (PB x1 x2 x3 x4 x5 x6) = x3;

pb_hi :: Pbnd -> Maybe (Rat, Bool);
pb_hi (PB x1 x2 x3 x4 x5 x6) = x4;

pb_eq :: Pbnd -> Maybe Rat;
pb_eq (PB x1 x2 x3 x4 x5 x6) = x5;

lo_okr :: Maybe (Rat, Bool) -> Rat -> Bool;
lo_okr l x = (case l of {
               Nothing -> True;
               Just (a, True) -> less_rat a x;
               Just (a, False) -> less_eq_rat a x;
             });

hi_okr :: Maybe (Rat, Bool) -> Rat -> Bool;
hi_okr h x = (case h of {
               Nothing -> True;
               Just (a, True) -> less_rat x a;
               Just (a, False) -> less_eq_rat x a;
             });

excl :: Pbnd -> Rat -> Bool;
excl b d = (case pb_eq b of {
             Nothing -> not (lo_okr (pb_lo b) d) || not (hi_okr (pb_hi b) d);
             Just e -> not (equal_rat e d);
           });

left :: forall a b. a -> Sum_bot a b;
left x = Sumbot (Inl x);

rep_lpoly_impl ::
  forall b a. (Zero b, Linorder a) => Lpoly_impl b a -> (b, [(a, b)]);
rep_lpoly_impl (Abs_lpoly_impl x) = x;

vars_coeffs_impl ::
  forall a b. (Zero a, Linorder b) => Lpoly_impl a b -> [(b, a)];
vars_coeffs_impl xa = snd (rep_lpoly_impl xa);

coeffs_l :: forall a b. (Zero a, Linorder b) => Lpoly a b -> [a];
coeffs_l (Lpoly_of p) = map snd (vars_coeffs_impl p);

lit_to_mf :: forall a. Literal (Mia_atom a) -> Mia_formula a;
lit_to_mf (Pos (ArithAtom c)) = Lit True c;
lit_to_mf (Neg (ArithAtom c)) = Lit False c;
lit_to_mf (Pos (BoolAtom b)) = BVar True b;
lit_to_mf (Neg (BoolAtom b)) = BVar False b;

int_of_rat :: Rat -> Int;
int_of_rat x = fst (quotient_of x);

is_int_rata :: Rat -> Bool;
is_int_rata x = equal_int (snd (quotient_of x)) one_int;

constant_lpoly_impl :: forall a b. (Zero a, Linorder b) => Lpoly_impl a b -> a;
constant_lpoly_impl xa = fst (rep_lpoly_impl xa);

eval_l :: forall a b. (Linorder a, Comm_ring b) => (a -> b) -> Lpoly b a -> b;
eval_l alpha (Lpoly_of p) =
  plus (constant_lpoly_impl p)
    (sum_list (map (\ (x, c) -> times c (alpha x)) (vars_coeffs_impl p)));

filter_0 :: forall a b. (Zero b, Eq b) => [(a, b)] -> [(a, b)];
filter_0 = filter (\ p -> not (snd p == zero));

map_lpoly_impl ::
  forall a b.
    (Zero a, Eq a, Linorder b) => (a -> a) -> Lpoly_impl a b -> Lpoly_impl a b;
map_lpoly_impl xb xc =
  Abs_lpoly_impl (case rep_lpoly_impl xc of {
                   (c, vcs) -> (xb c, filter_0 (map (map_prod id xb) vcs));
                 });

sdiv_lpoly_impl ::
  forall a b.
    (Zero a, Eq a, Divide a,
      Linorder b) => Lpoly_impl a b -> a -> Lpoly_impl a b;
sdiv_lpoly_impl p x = map_lpoly_impl (\ y -> divide y x) p;

sdiv_l :: forall a. (Linorder a) => Lpoly Int a -> Int -> Lpoly Int a;
sdiv_l (Lpoly_of p) x = Lpoly_of (sdiv_lpoly_impl p x);

equal_krel :: Krel -> Krel -> Bool;
equal_krel KEQ KNEQ = False;
equal_krel KNEQ KEQ = False;
equal_krel KGEQ KNEQ = False;
equal_krel KNEQ KGEQ = False;
equal_krel KGEQ KEQ = False;
equal_krel KEQ KGEQ = False;
equal_krel KLEQ KNEQ = False;
equal_krel KNEQ KLEQ = False;
equal_krel KLEQ KEQ = False;
equal_krel KEQ KLEQ = False;
equal_krel KLEQ KGEQ = False;
equal_krel KGEQ KLEQ = False;
equal_krel KGT KNEQ = False;
equal_krel KNEQ KGT = False;
equal_krel KGT KEQ = False;
equal_krel KEQ KGT = False;
equal_krel KGT KGEQ = False;
equal_krel KGEQ KGT = False;
equal_krel KGT KLEQ = False;
equal_krel KLEQ KGT = False;
equal_krel KLT KNEQ = False;
equal_krel KNEQ KLT = False;
equal_krel KLT KEQ = False;
equal_krel KEQ KLT = False;
equal_krel KLT KGEQ = False;
equal_krel KGEQ KLT = False;
equal_krel KLT KLEQ = False;
equal_krel KLEQ KLT = False;
equal_krel KLT KGT = False;
equal_krel KGT KLT = False;
equal_krel KNEQ KNEQ = True;
equal_krel KEQ KEQ = True;
equal_krel KGEQ KGEQ = True;
equal_krel KLEQ KLEQ = True;
equal_krel KGT KGT = True;
equal_krel KLT KLT = True;

poly_key :: Linear_poly -> Poly_key;
poly_key p = Poly_Key (lp_ientries p);

binary_power :: forall a. (Monoid_mult a) => a -> Nat -> a;
binary_power x n =
  (if equal_nat n zero_nat then one
    else (case divmod_nat n (nat_of_integer (2 :: Integer)) of {
           (d, r) -> let {
                       rec = binary_power (times x x) d;
                     } in (if equal_nat r zero_nat then rec else times rec x);
         }));

cube_cap :: Integer;
cube_cap = binary_power (2 :: Integer) (nat_of_integer (31 :: Integer));

cap_cubes :: Integer -> Integer;
cap_cubes n = min n cube_cap;

krel_of :: Bool -> Constraint -> (Krel, (Linear_poly, Rat));
krel_of pol (LT p c) = ((if pol then KLT else KGEQ), (p, c));
krel_of pol (GT p c) = ((if pol then KGT else KLEQ), (p, c));
krel_of pol (LEQ p c) = ((if pol then KLEQ else KGT), (p, c));
krel_of pol (GEQ p c) = ((if pol then KGEQ else KLT), (p, c));
krel_of pol (EQ p c) = ((if pol then KEQ else KNEQ), (p, c));

to_kf_main :: Set Nat -> Mia_formula Nat -> (Integer, Kformula);
to_kf_main i (Conj fs) =
  let {
    rs = map (to_kf_main i) fs;
    n = foldr (\ r m -> cap_cubes (fst r * m)) rs (1 :: Integer);
  } in (n, KConj (map snd
                   (if n == (1 :: Integer) then rs else msort_key fst rs)));
to_kf_main i (Disj fs) =
  let {
    rs = map (to_kf_main i) fs;
    n = cap_cubes (sum_list (map fst rs));
  } in (n, KDisj (map snd
                   (if n == (1 :: Integer) then rs else msort_key fst rs)));
to_kf_main i (Lit pol c) =
  (case krel_of pol c of {
    (r, (p, d)) ->
      ((if equal_krel r KNEQ then (2 :: Integer) else (1 :: Integer)),
        KLit (poly_key p) p (int_poly i p) r d);
  });
to_kf_main i (BVar pol b) = ((1 :: Integer), KBVar pol b);

to_kf :: Set Nat -> Mia_formula Nat -> Kformula;
to_kf i f = snd (to_kf_main i f);

right :: forall a b. a -> Sum_bot b a;
right x = Sumbot (Inr x);

lookup_sorted :: forall a b. (Eq a, Linorder a, Zero b) => [(a, b)] -> a -> b;
lookup_sorted [] x = zero;
lookup_sorted ((y, a) : ys) x =
  (if less y x then lookup_sorted ys x else (if y == x then a else zero));

coeff_lpoly_impl ::
  forall a b. (Zero a, Eq b, Linorder b) => Lpoly_impl a b -> b -> a;
coeff_lpoly_impl p x = lookup_sorted (vars_coeffs_impl p) x;

coeff_l :: forall a b. (Zero a, Eq b, Linorder b) => Lpoly a b -> b -> a;
coeff_l (Lpoly_of p) x = coeff_lpoly_impl p x;

const_lpoly_impl :: forall a b. (Zero a, Linorder b) => a -> Lpoly_impl a b;
const_lpoly_impl xa = Abs_lpoly_impl (xa, []);

const_l :: forall a b. (Zero a, Linorder b) => a -> Lpoly a b;
const_l c = Lpoly_of (const_lpoly_impl c);

min_var ::
  forall a b.
    (Ordered_ab_group_add_abs a, Eq a, Linorder a,
      Linorder b) => Lpoly a b -> b;
min_var (Lpoly_of p) = let {
                         xcs = vars_coeffs_impl p;
                         axcs = map (map_prod id absa) xcs;
                         m = min_list (map snd axcs);
                       } in (case filter (\ xa -> snd xa == m) axcs of {
                              (x, _) : _ -> x;
                            });

set_ne :: [Rat] -> Pbnd -> Pbnd;
set_ne ds (PB p i lo hi eo ne) = PB p i lo hi eo ds;

upd_hi :: (Rat, Bool) -> Maybe (Rat, Bool) -> Maybe (Rat, Bool);
upd_hi h hi =
  (case hi of {
    Nothing -> Just h;
    Just ha ->
      (if less_rat (fst h) (fst ha) || equal_rat (fst h) (fst ha) && snd h
        then Just h else Just ha);
  });

upd_lo :: (Rat, Bool) -> Maybe (Rat, Bool) -> Maybe (Rat, Bool);
upd_lo l lo =
  (case lo of {
    Nothing -> Just l;
    Just la ->
      (if less_rat (fst la) (fst l) || equal_rat (fst l) (fst la) && snd l
        then Just l else Just la);
  });

bval :: Mapping Nat (Nat, Maybe Int) -> Nat -> Maybe Int;
bval m x = snd (the (lookupb m x));

slot :: Mapping Nat (Nat, Maybe Int) -> Nat -> (Nat, Int);
slot m x = (fst (the (lookupb m x)), (case bval m x of {
                                       Nothing -> zero_int;
                                       Just c -> c;
                                     }));

pb_ne :: Pbnd -> [Rat];
pb_ne (PB x1 x2 x3 x4 x5 x6) = x6;

pb_consistent :: Pbnd -> Bool;
pb_consistent b =
  (case (pb_lo b, pb_hi b) of {
    (Nothing, _) -> True;
    (Just (_, _), Nothing) -> True;
    (Just (a, s), Just (c, t)) ->
      less_rat a c || equal_rat a c && not s && not t;
  }) &&
    (case pb_eq b of {
      Nothing -> True;
      Just e ->
        lo_okr (pb_lo b) e && hi_okr (pb_hi b) e && not (membera (pb_ne b) e);
    });

add_rel :: Krel -> Rat -> Pbnd -> Maybe Pbnd;
add_rel KLT c (PB p i lo hi eo ne) =
  Just (PB p i lo (upd_hi (c, True) hi) eo ne);
add_rel KLEQ c (PB p i lo hi eo ne) =
  Just (PB p i lo (upd_hi (c, False) hi) eo ne);
add_rel KGT c (PB p i lo hi eo ne) =
  Just (PB p i (upd_lo (c, True) lo) hi eo ne);
add_rel KGEQ c (PB p i lo hi eo ne) =
  Just (PB p i (upd_lo (c, False) lo) hi eo ne);
add_rel KEQ c (PB p i lo hi eo ne) =
  (case eo of {
    Nothing -> Just (PB p i lo hi (Just c) ne);
    Just e -> (if equal_rat e c then Just (PB p i lo hi eo ne) else Nothing);
  });
add_rel KNEQ c (PB p i lo hi eo ne) = Just (PB p i lo hi eo (c : ne));

add_check :: Krel -> Rat -> Pbnd -> Maybe Pbnd;
add_check r c b = (case add_rel r c b of {
                    Nothing -> Nothing;
                    Just ba -> (if pb_consistent ba then Just ba else Nothing);
                  });

empty_pb :: Linear_poly -> Bool -> Pbnd;
empty_pb p i = PB p i Nothing Nothing Nothing [];

add_lit ::
  Poly_key ->
    Linear_poly ->
      Bool ->
        Krel ->
          Rat ->
            Mapping Poly_key Pbnd ->
              [Poly_key] -> Maybe (Mapping Poly_key Pbnd, [Poly_key]);
add_lit k p i r d cm ks =
  (case lookupb cm k of {
    Nothing ->
      map_option (\ b -> (updateb k b cm, k : ks))
        (add_check r d (empty_pb p i));
    Just b -> map_option (\ ba -> (updateb k ba cm, ks)) (add_check r d b);
  });

add_bvar :: Bool -> Nat -> Mapping Nat Bool -> Maybe (Mapping Nat Bool);
add_bvar pol b bm = (case lookupb bm b of {
                      Nothing -> Just (updateb b pol bm);
                      Just pola -> (if pol == pola then Just bm else Nothing);
                    });

pb_int :: Pbnd -> Bool;
pb_int (PB x1 x2 x3 x4 x5 x6) = x2;

split_hi :: Pbnd -> Rat -> Maybe Pbnd;
split_hi b d =
  (if pb_int b then add_check KGEQ (of_int (plus_int (floor_rat d) one_int)) b
    else add_check KGT d b);

split_lo :: Pbnd -> Rat -> Maybe Pbnd;
split_lo b d =
  (if pb_int b then add_check KLEQ (of_int (minus_int (ceiling d) one_int)) b
    else add_check KLT d b);

atm_of :: forall a. Literal a -> a;
atm_of (Pos x1) = x1;
atm_of (Neg x2) = x2;

is_pos :: forall a. Literal a -> Bool;
is_pos (Pos x1) = True;
is_pos (Neg x2) = False;

constant_l :: forall a b. (Zero a, Linorder b) => Lpoly a b -> a;
constant_l (Lpoly_of p) = constant_lpoly_impl p;

satisfies_constraint ::
  forall a. (Eq a, Lrv a) => (Nat -> a) -> Constraint -> Bool;
satisfies_constraint v (LT l r) = less (valuate l v) (scaleRat r one);
satisfies_constraint v (GT l r) = less (scaleRat r one) (valuate l v);
satisfies_constraint v (LEQ l r) = less_eq (valuate l v) (scaleRat r one);
satisfies_constraint v (GEQ l r) = less_eq (scaleRat r one) (valuate l v);
satisfies_constraint v (EQ l r) = valuate l v == scaleRat r one;

bnb_sel ::
  [Nat] ->
    (Nat -> Maybe Int) -> (Nat -> Maybe Int) -> (Nat -> Rat) -> Maybe Nat;
bnb_sel is l u v =
  let {
    cands = filter (\ x -> not (is_int_rata (v x))) is;
    known = filter (\ x -> not (is_none (l x)) && not (is_none (u x))) cands;
  } in (if not (null known)
         then Just (arg_min_list (\ x -> minus_int (the (u x)) (the (l x)))
                     known)
         else (if not (null cands) then Just (hda cands) else Nothing));

opt_max :: Maybe Int -> Maybe Int -> Maybe Int;
opt_max (Just c) (Just d) = Just (max c d);
opt_max Nothing d = d;
opt_max (Just v) Nothing = Just v;

hint_lb ::
  Mapping Nat (Maybe Int, Maybe Int) ->
    Mapping Nat (Nat, Maybe Int) -> Nat -> Maybe Int;
hint_lb h lb x = opt_max (bval lb x) (bind (lookupb h x) fst);

opt_min :: Maybe Int -> Maybe Int -> Maybe Int;
opt_min (Just c) (Just d) = Just (min c d);
opt_min Nothing d = d;
opt_min (Just v) Nothing = Just v;

hint_ub ::
  Mapping Nat (Maybe Int, Maybe Int) ->
    Mapping Nat (Nat, Maybe Int) -> Nat -> Maybe Int;
hint_ub h ub x = opt_min (bval ub x) (bind (lookupb h x) snd);

vars_l_list :: forall a b. (Zero a, Linorder b) => Lpoly a b -> [b];
vars_l_list (Lpoly_of p) = map fst (vars_coeffs_impl p);

i_bounds_to_constraints ::
  forall a.
    [Nat] -> (Nat -> (a, Int)) -> (Nat -> (a, Int)) -> [(a, Constraint)];
i_bounds_to_constraints is lb ub =
  map (\ x -> (fst (lb x), GEQ (var x) (of_int (snd (lb x))))) is ++
    map (\ x -> (fst (ub x), LEQ (var x) (of_int (snd (ub x))))) is;

bnb_init ::
  [Constraint] ->
    [Nat] ->
      ([(Nat, Constraint)],
        (Mapping Nat (Nat, Maybe Int),
          (Mapping Nat (Nat, Maybe Int), Sum [Nat] (Simplex_state Nat))));
bnb_init cs is =
  let {
    n = size_list is;
    lb = of_alist (map (\ x -> (x, (index is x, Nothing))) is);
    ub = of_alist (map (\ x -> (x, (plus_nat n (index is x), Nothing))) is);
    csa = zip (upt (plus_nat n n) (plus_nat (plus_nat n n) (size_list cs))) cs;
    bs = i_bounds_to_constraints is (slot lb) (slot ub) ++ csa;
  } in (csa, (lb, (ub, assert_all_simplex (map fst csa) (init_simplex bs))));

atom_to_qdnsconstr :: Atom Rat -> Ns_constraint QDelta;
atom_to_qdnsconstr atm = (case atm of {
                           Leq x qdcnst -> LEQ_ns (var x) (Q qdcnst);
                           Geq x qdcnst -> GEQ_ns (var x) (Q qdcnst);
                         });

atom_to_qdatom :: Atom Rat -> Atom QDelta;
atom_to_qdatom atm = (case atm of {
                       Leq vr c -> Leq vr (Q c);
                       Geq vr c -> Geq vr (Q c);
                     });

update_iatom_in_state ::
  Simplex_state Nat -> (Nat, Atom Rat) -> Simplex_state Nat;
update_iatom_in_state s iatm =
  (case s of {
    Simplex_State (cs, ((asi, (tv, ui)), l3s)) ->
      let {
        csa = list_update cs (fst iatm) (atom_to_qdnsconstr (snd iatm));
        asia = updateb (fst iatm) [(fst iatm, atom_to_qdatom (snd iatm))] asi;
      } in Simplex_State (csa, ((asia, (tv, ui)), l3s));
  });

sum_to_option :: forall a b. Sum a b -> Maybe b;
sum_to_option (Inr x) = Just x;
sum_to_option (Inl uu) = Nothing;

bnb_update_state ::
  Simplex_state Nat -> (Nat, Atom Rat) -> Maybe (Simplex_state Nat);
bnb_update_state s iatm =
  sum_to_option (assert_simplex (fst iatm) (update_iatom_in_state s iatm));

bnb_core ::
  Simplex_configuration ->
    Mapping Nat (Maybe Int, Maybe Int) ->
      [Nat] ->
        Mapping Nat (Nat, Maybe Int) ->
          Mapping Nat (Nat, Maybe Int) ->
            Simplex_state Nat -> Sum_bot () (Nat -> Rat);
bnb_core cfg h is lb ub s =
  (case check_simplex_sel cfg s of {
    (x, Nothing) ->
      let {
        v = solution_simplex x;
      } in (case bnb_sel is (hint_lb h lb) (hint_ub h ub) v of {
             Nothing -> right v;
             Just xa ->
               let {
                 lbx = fst (the (lookupb lb xa));
                 ubx = fst (the (lookupb ub xa));
                 new_leq = (ubx, Leq xa (of_int (floor_rat (v xa))));
                 new_geq = (lbx, Geq xa (of_int (ceiling (v xa))));
                 uba = updateb xa (ubx, Just (floor_rat (v xa))) ub;
                 lba = updateb xa (lbx, Just (ceiling (v xa))) lb;
               } in catch_error (case bnb_update_state x new_leq of {
                                  Nothing -> left ();
                                  Just a -> bnb_core cfg h is lb uba a;
                                })
                      (\ _ -> (case bnb_update_state x new_geq of {
                                Nothing -> left ();
                                Just a -> bnb_core cfg h is lba ub a;
                              }));
           });
    (_, Just _) -> left ();
  });

branch_and_bound_main ::
  Simplex_configuration ->
    Mapping Nat (Maybe Int, Maybe Int) ->
      [Constraint] -> [Nat] -> Sum_bot () (Nat -> Rat);
branch_and_bound_main cfg h cs is =
  (case bnb_init cs is of {
    (_, (_, (_, Inl _))) -> left ();
    (_, (lb, (ub, Inr a))) -> bnb_core cfg h is lb ub a;
  });

case_sum_bot :: forall a b c. a -> (b -> a) -> (c -> a) -> Sum_bot b c -> a;
case_sum_bot f g h (Sumbot p) = (case p of {
                                  Inl a -> g a;
                                  Inr a -> h a;
                                });

bnb_solve :: Simplex_configuration -> Bnb_problem -> Maybe (Nat -> Rat);
bnb_solve cfg p =
  case_sum_bot Nothing (\ _ -> Nothing) (\ w -> Just (bnb_back p w))
    (branch_and_bound_main cfg (bnb_hint p) (bnb_cs p) (bnb_ints p));

rep_to_bnb_problem ::
  To_bnb_problem -> Bool -> [Constraint] -> Int_vars -> Maybe Bnb_problem;
rep_to_bnb_problem (Abs_to_bnb_problem x) = x;

bnb_problem ::
  To_bnb_problem -> Bool -> [Constraint] -> Int_vars -> Maybe Bnb_problem;
bnb_problem x = rep_to_bnb_problem x;

branch_and_bound ::
  Simplex_configuration ->
    Bool -> To_bnb_problem -> [Constraint] -> Int_vars -> Maybe (Nat -> Rat);
branch_and_bound cfg assert_sat tbnb cs is =
  (case bnb_problem tbnb assert_sat cs is of {
    Nothing -> Nothing;
    Just a -> bnb_solve cfg a;
  });

branch_and_bound_int ::
  Simplex_configuration ->
    Bool -> To_bnb_problem -> [Constraint] -> Maybe (Nat -> Int);
branch_and_bound_int cfg assert_sat tbnb cs =
  map_option (\ v x -> int_of_rat (v x))
    (branch_and_bound cfg assert_sat tbnb cs all_Variables);

lpoly_impl_scaled :: Rat -> [(Nat, Rat)] -> Rat -> Lpoly_impl Int Nat;
lpoly_impl_scaled xc xd xe =
  Abs_lpoly_impl
    (floor_rat (times_rat (uminus_rat xc) xe),
      (if sorted_adj_gen less_nat (map fst xd)
        then filter (\ xca -> not (equal_int (snd xca) zero_int))
               (map (\ (x, a) -> (x, floor_rat (times_rat xc a))) xd)
        else []));

lp_common_denom :: Linear_poly -> Rat -> Int;
lp_common_denom p c =
  fold (lcm_int . (\ r -> snd (quotient_of r))) (c : map snd (lp_entries p))
    one_int;

lpoly_of_linear_poly :: Linear_poly -> Rat -> Lpoly Int Nat;
lpoly_of_linear_poly p c =
  Lpoly_of (lpoly_impl_scaled (of_int (lp_common_denom p c)) (lp_entries p) c);

merge_coeffs_main ::
  forall a b.
    (Zero a, Eq b,
      Linorder b) => (a -> a -> a) -> [(b, a)] -> [(b, a)] -> [(b, a)];
merge_coeffs_main f ((x, c) : xs) ((y, d) : ys) =
  (if x == y then (x, f c d) : merge_coeffs_main f xs ys
    else (if less x y then (x, f c zero) : merge_coeffs_main f xs ((y, d) : ys)
           else (y, f zero d) : merge_coeffs_main f ((x, c) : xs) ys));
merge_coeffs_main f [] ys = map (map_prod id (f zero)) ys;
merge_coeffs_main f (v : va) [] = map (map_prod id (\ x -> f x zero)) (v : va);

merge_coeffs ::
  forall a b.
    (Zero a, Eq a, Eq b,
      Linorder b) => (a -> a -> a) -> [(b, a)] -> [(b, a)] -> [(b, a)];
merge_coeffs f xs ys = filter_0 (merge_coeffs_main f xs ys);

plus_lpoly_impl ::
  forall a b.
    (Ab_group_add a, Eq a, Eq b,
      Linorder b) => Lpoly_impl a b -> Lpoly_impl a b -> Lpoly_impl a b;
plus_lpoly_impl xb xc =
  Abs_lpoly_impl
    ((case rep_lpoly_impl xb of {
       (c, vxs) -> (\ (d, vys) -> (plus c d, merge_coeffs plus vxs vys));
     })
      (rep_lpoly_impl xc));

plus_lpoly ::
  forall a b.
    (Ab_group_add a, Eq a, Eq b,
      Linorder b) => Lpoly a b -> Lpoly a b -> Lpoly a b;
plus_lpoly (Lpoly_of p) (Lpoly_of q) = Lpoly_of (plus_lpoly_impl p q);

constraint_to_dio :: Constraint -> ([Lpoly Int Nat], [Lpoly Int Nat]);
constraint_to_dio c =
  (case c of {
    LT p r -> ([], [plus_lpoly (lpoly_of_linear_poly p r) (const_l one_int)]);
    GT p r ->
      ([], [plus_lpoly
              (lpoly_of_linear_poly (uminus_linear_poly p) (uminus_rat r))
              (const_l one_int)]);
    LEQ p r -> ([], [lpoly_of_linear_poly p r]);
    GEQ p r ->
      ([], [lpoly_of_linear_poly (uminus_linear_poly p) (uminus_rat r)]);
    EQ p r -> ([lpoly_of_linear_poly p r], []);
  });

constraints_to_dio :: [Constraint] -> ([Lpoly Int Nat], [Lpoly Int Nat]);
constraints_to_dio cs = let {
                          eis = map constraint_to_dio cs;
                        } in (concatMap fst eis, concatMap snd eis);

int_row_of_lpoly :: Lpoly_impl Int Nat -> Int_row;
int_row_of_lpoly p = Abs_int_row (one_int, vars_coeffs_impl p);

linear_poly_of_lpoly :: Lpoly Int Nat -> Linear_poly;
linear_poly_of_lpoly (Lpoly_of p) = LP_Int (int_row_of_lpoly p);

dlineq_to_constraint :: Lpoly Int Nat -> Constraint;
dlineq_to_constraint p =
  LEQ (linear_poly_of_lpoly p) (of_int (uminus_int (constant_l p)));

lineq_to_unit_cube_constraint :: Lpoly Int Nat -> Constraint;
lineq_to_unit_cube_constraint p =
  (case dlineq_to_constraint p of {
    LEQ q c ->
      LEQ q (minus_rat c
              (fract (sum_list (map abs_int (coeffs_l p)))
                (Int_of_integer (2 :: Integer))));
  });

nearest_int_rat :: Rat -> Int;
nearest_int_rat x =
  let {
    fx = floor_rat x;
  } in (if less_eq_rat
             (divide_rat one_rat (of_int (Int_of_integer (2 :: Integer))))
             (minus_rat x (of_int fx))
         then plus_int fx one_int else fx);

unit_cube_test ::
  Simplex_configuration -> [Lpoly Int Nat] -> Maybe (Nat -> Int);
unit_cube_test cfg ineqs =
  (case simplex_sel cfg (map lineq_to_unit_cube_constraint ineqs) of {
    Inl _ -> Nothing;
    Inr alpha -> Just (\ x -> nearest_int_rat (map2fun alpha x));
  });

rbt_of_solution ::
  forall a. (Linorder a) => [(a, Lpoly Int a)] -> Rbt a (Lpoly Int a);
rbt_of_solution s = foldr (\ (a, b) -> insert a b) s empty;

gcd_coeffs_l :: forall a b. (Semiring_Gcd a, Linorder b) => Lpoly a b -> a;
gcd_coeffs_l (Lpoly_of p) = fold (gcd . snd) (vars_coeffs_impl p) zero;

simplify_dleq ::
  forall a. (Linorder a) => Lpoly Int a -> Sum (Lpoly Int a) Bool;
simplify_dleq p =
  let {
    g = gcd_coeffs_l p;
    c = constant_l p;
  } in (if equal_int g zero_int then Inr (equal_int c zero_int)
         else (if equal_int g one_int then Inl p
                else (if dvd g c then Inl (sdiv_l p g) else Inr False)));

update_main_0 :: forall a b. (Eq a, Linorder a) => a -> [(a, b)] -> [(a, b)];
update_main_0 x ((y, b) : zs) =
  (if less y x then (y, b) : update_main_0 x zs
    else (if x == y then zs else (y, b) : zs));
update_main_0 x [] = [];

update_main ::
  forall a b. (Eq a, Linorder a, Zero b) => a -> b -> [(a, b)] -> [(a, b)];
update_main x a ((y, b) : zs) =
  (if less y x then (y, b) : update_main x a zs
    else (if x == y then (y, a) : zs else (x, a) : (y, b) : zs));
update_main x a [] = [(x, a)];

update_lpoly_impl ::
  forall b a.
    (Eq b, Linorder b, Zero a,
      Eq a) => b -> a -> Lpoly_impl a b -> Lpoly_impl a b;
update_lpoly_impl xc xd xe =
  Abs_lpoly_impl
    (case rep_lpoly_impl xe of {
      (c, vs) ->
        (if xd == zero then (c, update_main_0 xc vs)
          else (c, update_main xc xd vs));
    });

smult_lpoly_impl ::
  forall a b.
    (Times a, Zero a, Eq a,
      Linorder b) => a -> Lpoly_impl a b -> Lpoly_impl a b;
smult_lpoly_impl x p = map_lpoly_impl (times x) p;

substitute_l_impl ::
  forall a b.
    (Eq a, Linorder a, Eq b,
      Comm_ring b) => a -> Lpoly_impl b a -> Lpoly_impl b a -> Lpoly_impl b a;
substitute_l_impl x p q =
  let {
    c = lookup_sorted (vars_coeffs_impl q) x;
  } in (if c == zero then q
         else plus_lpoly_impl (update_lpoly_impl x zero q)
                (smult_lpoly_impl c p));

substitute_l ::
  forall a b.
    (Eq a, Linorder a, Eq b,
      Comm_ring b) => a -> Lpoly b a -> Lpoly b a -> Lpoly b a;
substitute_l x (Lpoly_of p) (Lpoly_of q) = Lpoly_of (substitute_l_impl x p q);

subst_simp ::
  forall a.
    (Eq a,
      Linorder a) => a -> Lpoly Int a -> [Lpoly Int a] -> Maybe [Lpoly Int a];
subst_simp x e [] = Just [];
subst_simp x e (f : fs) =
  (if equal_int (coeff_l f x) zero_int
    then map_option (\ a -> f : a) (subst_simp x e fs)
    else (case simplify_dleq (substitute_l x e f) of {
           Inl g -> map_option (\ a -> g : a) (subst_simp x e fs);
           Inr True -> subst_simp x e fs;
           Inr False -> Nothing;
         }));

uminus_lpoly_impl ::
  forall a b. (Ab_group_add a, Linorder b) => Lpoly_impl a b -> Lpoly_impl a b;
uminus_lpoly_impl xa =
  Abs_lpoly_impl (case rep_lpoly_impl xa of {
                   (c, vcs) -> (uminus c, map (map_prod id uminus) vcs);
                 });

uminus_lpoly ::
  forall a b. (Ab_group_add a, Linorder b) => Lpoly a b -> Lpoly a b;
uminus_lpoly (Lpoly_of p) = Lpoly_of (uminus_lpoly_impl p);

minus_lpoly_impl ::
  forall a b.
    (Ab_group_add a, Eq a, Eq b,
      Linorder b) => Lpoly_impl a b -> Lpoly_impl a b -> Lpoly_impl a b;
minus_lpoly_impl xb xc =
  Abs_lpoly_impl
    ((case rep_lpoly_impl xb of {
       (c, vxs) -> (\ (d, vys) -> (minus c d, merge_coeffs minus vxs vys));
     })
      (rep_lpoly_impl xc));

minus_lpoly ::
  forall a b.
    (Ab_group_add a, Eq a, Eq b,
      Linorder b) => Lpoly a b -> Lpoly a b -> Lpoly a b;
minus_lpoly (Lpoly_of p) (Lpoly_of q) = Lpoly_of (minus_lpoly_impl p q);

reorder_for_var ::
  forall a b.
    (Eq a, Linorder a, Ab_group_add b, Comm_monoid_mult b, Eq b,
      Zero_neq_one b) => a -> Lpoly b a -> Lpoly b a;
reorder_for_var x p =
  (if coeff_l p x == one then uminus_lpoly (minus_lpoly p (var_l x))
    else plus_lpoly p (var_l x));

reorder_nontriv_var_impl ::
  forall a b.
    (Eq a, Linorder a, One b, Uminus b, Zero b, Eq b,
      Divide b) => a -> Lpoly_impl b a -> a -> Lpoly_impl b a;
reorder_nontriv_var_impl x p y =
  let {
    c = coeff_lpoly_impl p x;
  } in update_lpoly_impl y (uminus one)
         (update_lpoly_impl x one (sdiv_lpoly_impl p c));

reorder_nontriv_var ::
  forall a. (Eq a, Linorder a) => a -> Lpoly Int a -> a -> Lpoly Int a;
reorder_nontriv_var x (Lpoly_of p) y =
  Lpoly_of (reorder_nontriv_var_impl x p y);

dleq_solver_lazy ::
  forall a.
    (Eq a,
      Linorder a) => (Nat -> a) ->
                       Nat ->
                         [(a, Lpoly Int a)] ->
                           [Lpoly Int a] -> Maybe [(a, Lpoly Int a)];
dleq_solver_lazy fv n s es =
  (case es of {
    [] -> Just s;
    p : fs ->
      let {
        x = min_var p;
        c = abs_int (coeff_l p x);
      } in (if equal_int c one_int
             then let {
                    e = reorder_for_var x p;
                  } in bind (subst_simp x e fs)
                         (dleq_solver_lazy fv n ((x, e) : s))
             else let {
                    y = fv n;
                    q = reorder_nontriv_var x p y;
                    e = reorder_for_var x q;
                  } in bind (subst_simp x e (p : fs))
                         (dleq_solver_lazy fv (suc n) ((x, e) : s)));
  });

lpoly_merge_adj ::
  forall a b. (Eq a, Comm_monoid_add b) => [(a, b)] -> [(a, b)];
lpoly_merge_adj ((x, a) : (y, b) : xs) =
  (if x == y then lpoly_merge_adj ((x, plus a b) : xs)
    else (x, a) : lpoly_merge_adj ((y, b) : xs));
lpoly_merge_adj [] = [];
lpoly_merge_adj [v] = [v];

lpoly_normalize ::
  forall a b.
    (Eq a, Linorder a, Comm_monoid_add b, Eq b) => [(a, b)] -> [(a, b)];
lpoly_normalize xs =
  filter (\ e -> not (snd e == zero)) (lpoly_merge_adj (sort_key fst xs));

lpoly_impl_of_list ::
  forall a b.
    (Comm_monoid_add a, Eq a, Eq b,
      Linorder b) => a -> [(b, a)] -> Lpoly_impl a b;
lpoly_impl_of_list xb xc = Abs_lpoly_impl (xb, lpoly_normalize xc);

lpoly_entries :: forall a b. (Zero a, Linorder b) => Lpoly a b -> [(b, a)];
lpoly_entries (Lpoly_of p) = vars_coeffs_impl p;

substitute_all_l ::
  forall a b c.
    (Linorder a, Eq b, Comm_ring b, Eq c,
      Linorder c) => (a -> Lpoly b c) -> Lpoly b a -> Lpoly b c;
substitute_all_l sigma (Lpoly_of p) =
  Lpoly_of
    (lpoly_impl_of_list
      (plus (constant_lpoly_impl p)
        (sum_list
          (map (\ (x, c) -> times c (constant_l (sigma x)))
            (vars_coeffs_impl p))))
      (concatMap
        (\ (x, c) -> map (\ (y, d) -> (y, times c d)) (lpoly_entries (sigma x)))
        (vars_coeffs_impl p)));

apply_map ::
  forall a.
    (Eq a,
      Linorder a) => (a -> Maybe (Lpoly Int a)) -> Lpoly Int a -> Lpoly Int a;
apply_map m = substitute_all_l (\ y -> (case m y of {
 Nothing -> var_l y;
 Just q -> q;
                                       }));

back_subst_rbt ::
  forall a.
    (Eq a,
      Linorder a) => Rbt a (Lpoly Int a) ->
                       [(a, Lpoly Int a)] -> [(a, Lpoly Int a)];
back_subst_rbt m [] = [];
back_subst_rbt m ((x, e) : s) = let {
                                  f = apply_map (lookup m) e;
                                } in (x, f) : back_subst_rbt (insert x f m) s;

simplify_dleqs ::
  forall a. (Linorder a) => [Lpoly Int a] -> Maybe [Lpoly Int a];
simplify_dleqs [] = Just [];
simplify_dleqs (e : es) =
  (case simplify_dleq e of {
    Inl ea -> map_option (\ a -> ea : a) (simplify_dleqs es);
    Inr True -> simplify_dleqs es;
    Inr False -> Nothing;
  });

dleq_solver ::
  forall a.
    (Eq a,
      Linorder a) => ([a] -> Nat -> a) ->
                       [a] -> [Lpoly Int a] -> Maybe [(a, Lpoly Int a)];
dleq_solver fresh_var v e =
  let {
    fv = fresh_var (v ++ concatMap vars_l_list e);
  } in bind (simplify_dleqs e)
         (\ es ->
           map_option (back_subst_rbt empty)
             (dleq_solver_lazy fv zero_nat [] es));

equality_elim_for_inequalities ::
  forall a.
    (Eq a,
      Linorder a) => ([a] -> Nat -> a) ->
                       [Lpoly Int a] ->
                         [Lpoly Int a] ->
                           Maybe ([Lpoly Int a], (a -> Int) -> a -> Int);
equality_elim_for_inequalities fresh_var eqs ineqs =
  let {
    v = concatMap vars_l_list ineqs;
  } in (case dleq_solver fresh_var v eqs of {
         Nothing -> Nothing;
         Just s -> let {
                     m = rbt_of_solution s;
                     sigma = substitute_all_l (\ x -> (case lookup m x of {
                Nothing -> var_l x;
                Just p -> p;
              }));
                     adj = (\ alpha x -> (case lookup m x of {
   Nothing -> alpha x;
   Just a -> eval_l alpha a;
 }));
                   } in Just (map sigma ineqs, adj);
       });

fresh_vars_nat :: [Nat] -> Nat -> Nat;
fresh_vars_nat xs = let {
                      a = suc (maxa (set (zero_nat : xs)));
                    } in plus_nat a;

trivial_ineq :: forall a. (Linorder a) => Lpoly Int a -> Maybe Bool;
trivial_ineq c =
  (if null (vars_l_list c) then Just (less_eq_int (constant_l c) zero_int)
    else Nothing);

trivial_ineq_filter ::
  forall a. (Linorder a) => [Lpoly Int a] -> Maybe [Lpoly Int a];
trivial_ineq_filter [] = Just [];
trivial_ineq_filter (c : cs) =
  (case trivial_ineq c of {
    Nothing -> map_option (\ a -> c : a) (trivial_ineq_filter cs);
    Just True -> trivial_ineq_filter cs;
    Just False -> Nothing;
  });

change_const_impl ::
  forall a b. (Zero a, Linorder b) => a -> Lpoly_impl a b -> Lpoly_impl a b;
change_const_impl xb xc = Abs_lpoly_impl (case rep_lpoly_impl xc of {
   (_, a) -> (xb, a);
 });

change_const :: forall a b. (Zero a, Linorder b) => a -> Lpoly a b -> Lpoly a b;
change_const c (Lpoly_of p) = Lpoly_of (change_const_impl c p);

tighten_ineq :: forall a. (Linorder a) => Lpoly Int a -> Lpoly Int a;
tighten_ineq p =
  let {
    g = gcd_coeffs_l p;
    c = constant_l p;
  } in (if equal_int g one_int then p
         else let {
                d = uminus_int (divide_int (uminus_int c) g);
              } in change_const d (sdiv_l p g));

tighten_ineqs :: forall a. (Linorder a) => [Lpoly Int a] -> Maybe [Lpoly Int a];
tighten_ineqs cs = map_option (map tighten_ineq) (trivial_ineq_filter cs);

dio_elim_equations_and_tighten ::
  [Lpoly Int Nat] ->
    [Lpoly Int Nat] -> Maybe ([Lpoly Int Nat], (Nat -> Int) -> Nat -> Int);
dio_elim_equations_and_tighten eqs ineqs =
  (case equality_elim_for_inequalities fresh_vars_nat eqs ineqs of {
    Nothing -> Nothing;
    Just (ineqs2, adj) ->
      map_option (\ ineqs3 -> (ineqs3, adj)) (tighten_ineqs ineqs2);
  });

eq_finder_int_sel ::
  Simplex_configuration ->
    [Lpoly Int Nat] -> Maybe ([Lpoly Int Nat], [Lpoly Int Nat]);
eq_finder_int_sel cfg ineqs =
  (case (case (case let {
                      idx = upt zero_nat (size_list ineqs);
                      ics = zip idx (map dlineq_to_constraint ineqs);
                      icsa = concatMap index_constraint ics;
                    } in (icsa, (idx, ([], [])))
                of {
                (ics, (ineqsa, (sineqs, eqs))) ->
                  let {
                    s0 = init_simplex ics;
                  } in (case assert_all_simplex (index_of ineqsa sineqs eqs) s0
                         of {
                         Inl _ -> Nothing;
                         Inr s1 ->
                           (case check_simplex_sel cfg s1 of {
                             (x, Nothing) -> Just (x, (ineqsa, (sineqs, eqs)));
                             (_, Just _) -> Nothing;
                           });
                       });
              })
          of {
          Nothing -> Nothing;
          Just (s, (ineqsa, (_, eqs))) ->
            Just (case eq_finder_main_rat_sel cfg s ineqsa eqs of {
                   (_, (a, b)) -> (a, b);
                 });
        })
    of {
    Nothing -> Nothing;
    Just (idx_eq, _) ->
      let {
        i = set idx_eq;
        ics = zip (upt zero_nat (size_list ineqs)) ineqs;
      } in (case partition (\ (ia, _) -> member ia i) ics of {
             (eqs2, ineqs2) -> Just (map snd eqs2, map snd ineqs2);
           });
  });

dio_preprocess_main_sel ::
  Simplex_configuration ->
    [Lpoly Int Nat] -> Maybe ([Lpoly Int Nat], (Nat -> Int) -> Nat -> Int);
dio_preprocess_main_sel cfg ineqs =
  (case eq_finder_int_sel cfg ineqs of {
    Nothing -> Nothing;
    Just (eqs, ineqsa) ->
      (case eqs of {
        [] -> Just (ineqsa, id);
        _ : _ ->
          (case dio_elim_equations_and_tighten eqs ineqsa of {
            Nothing -> Nothing;
            Just (ineqsb, adj) ->
              map_option (map_prod id (\ a -> adj . a))
                (dio_preprocess_main_sel cfg ineqsb);
          });
      });
  });

dio_preprocess_sel ::
  Simplex_configuration ->
    [Lpoly Int Nat] ->
      [Lpoly Int Nat] -> Maybe ([Lpoly Int Nat], (Nat -> Int) -> Nat -> Int);
dio_preprocess_sel cfg eqs ineqs =
  (case dio_elim_equations_and_tighten eqs ineqs of {
    Nothing -> Nothing;
    Just (ineqsa, adj) ->
      map_option (map_prod id (\ a -> adj . a))
        (dio_preprocess_main_sel cfg ineqsa);
  });

bb_with_pre_solver ::
  Simplex_configuration -> To_bnb_problem -> [Constraint] -> Maybe (Nat -> Int);
bb_with_pre_solver cfg tbnb cs =
  (case constraints_to_dio cs of {
    (eqs, ineqs) ->
      (case dio_preprocess_sel cfg eqs ineqs of {
        Nothing -> Nothing;
        Just (ineqsa, adj) ->
          (case unit_cube_test cfg ineqsa of {
            Nothing ->
              map_option adj
                (branch_and_bound_int cfg True tbnb
                  (map dlineq_to_constraint ineqsa));
            Just v -> Just (adj v);
          });
      });
  });

lia_cs_solver_sel ::
  Simplex_configuration ->
    (To_bnb_problem, Lia_backend_solver) -> [Constraint] -> Maybe (Nat -> Int);
lia_cs_solver_sel cfg (mode, BB_Pre_Solver) cs = bb_with_pre_solver cfg mode cs;
lia_cs_solver_sel cfg (mode, BB_Solver) cs =
  branch_and_bound_int cfg False mode cs;

branch_and_bound_mixed ::
  Simplex_configuration ->
    To_bnb_problem -> [Constraint] -> Int_vars -> Maybe (Nat -> Rat);
branch_and_bound_mixed cfg tbnb cs is = (case bnb_problem tbnb False cs is of {
  Nothing -> Nothing;
  Just a -> bnb_solve cfg a;
});

default_prod :: forall a b. (Default a, Default b) => (a, b);
default_prod = (defaulta, defaulta);

vars_of_constraints :: [Constraint] -> [Nat];
vars_of_constraints cs =
  remdups_fast (concatMap (vars_list . lec_poly) (normalizea cs));

mixed_cs_main_solver_sel ::
  Simplex_configuration -> [Constraint] -> Int_vars -> Maybe (Nat -> Rat);
mixed_cs_main_solver_sel cfg cs is =
  (if all_int_vars is
    then map_option (\ a -> of_int . a) (lia_cs_solver_sel cfg default_prod cs)
    else (if null (int_vars_list is []) then (case simplex_sel cfg cs of {
       Inl _ -> Nothing;
       Inr v -> Just (map2fun v);
     })
           else (if all (is_int_var is) (vars_of_constraints cs)
                  then map_option (\ a -> of_int . a)
                         (lia_cs_solver_sel cfg default_prod cs)
                  else branch_and_bound_mixed cfg default_to_bnb_problem cs
                         is)));

constraint_polya :: Constraint -> Linear_poly;
constraint_polya (LT p r) = p;
constraint_polya (GT p r) = p;
constraint_polya (LEQ p r) = p;
constraint_polya (GEQ p r) = p;
constraint_polya (EQ p r) = p;

remove_const_constraints :: [Constraint] -> [Constraint];
remove_const_constraints cs =
  (case partition
          (\ c -> equal_linear_poly (constraint_polya c) zero_linear_poly) cs
    of {
    (consts, others) ->
      (if all (satisfies_constraint (\ _ -> zero_rat)) consts then others
        else [LEQ zero_linear_poly (uminus_rat one_rat)]);
  });

extract_eqs :: [Constraint] -> ([Constraint], [Constraint]);
extract_eqs cs = partition (\ a -> (case a of {
                                     LT _ _ -> False;
                                     GT _ _ -> False;
                                     LEQ _ _ -> False;
                                     GEQ _ _ -> False;
                                     EQ _ _ -> True;
                                   }))
                   cs;

coeff_size :: Rat -> Int;
coeff_size c = (case quotient_of c of {
                 (n, a) -> plus_int (abs_int n) a;
               });

better_var :: (Nat -> Nat) -> Linear_poly -> Nat -> Nat -> Bool;
better_var occ p z y =
  less_nat (occ z) (occ y) ||
    equal_nat (occ z) (occ y) &&
      less_int (coeff_size (coeff p z)) (coeff_size (coeff p y));

choose_var :: (Nat -> Nat) -> Set Nat -> Linear_poly -> Maybe Nat;
choose_var occ is p =
  (case filter (\ x -> not (member x is)) (vars_list p) of {
    [] -> Nothing;
    x : xs ->
      Just (foldl (\ y z -> (if better_var occ p z y then z else y)) x xs);
  });

map_constraint ::
  (Linear_poly -> Rat -> (Linear_poly, Rat)) -> Constraint -> Constraint;
map_constraint f (LT p r) = (case f p r of {
                              (a, b) -> LT a b;
                            });
map_constraint f (GT p r) = (case f p r of {
                              (a, b) -> GT a b;
                            });
map_constraint f (LEQ p r) = (case f p r of {
                               (a, b) -> LEQ a b;
                             });
map_constraint f (GEQ p r) = (case f p r of {
                               (a, b) -> GEQ a b;
                             });
map_constraint f (EQ p r) = (case f p r of {
                              (a, b) -> EQ a b;
                            });

subst_lp ::
  (Nat, (Linear_poly, Rat)) -> Linear_poly -> Rat -> (Linear_poly, Rat);
subst_lp s p r =
  (case s of {
    (x, (q, d)) ->
      let {
        c = coeff p x;
      } in (if equal_int (fst (quotient_of c)) zero_int then (p, r)
             else (subst_var x q p, minus_rat r (times_rat c d)));
  });

subst_constraint :: (Nat, (Linear_poly, Rat)) -> Constraint -> Constraint;
subst_constraint s = map_constraint (subst_lp s);

apply_subs :: [(Nat, (Linear_poly, Rat))] -> Constraint -> Constraint;
apply_subs s c = foldr subst_constraint s c;

solve_eq :: Nat -> Linear_poly -> Rat -> (Nat, (Linear_poly, Rat));
solve_eq x p r =
  let {
    c = coeff p x;
  } in (x, (scaleRat_linear_poly (uminus_rat (inverse_rat c))
              (minus_linear_poly p (scaleRat_linear_poly c (var x))),
             divide_rat r c));

elim_eqs_main ::
  Set Nat ->
    (Nat -> Nat) ->
      [(Nat, (Linear_poly, Rat))] ->
        [Constraint] ->
          [Constraint] -> ([(Nat, (Linear_poly, Rat))], [Constraint]);
elim_eqs_main is occ s kept [] = (s, kept);
elim_eqs_main is occ s kept (e : es) =
  (case apply_subs s e of {
    LT _ _ -> elim_eqs_main is occ s (e : kept) es;
    GT _ _ -> elim_eqs_main is occ s (e : kept) es;
    LEQ _ _ -> elim_eqs_main is occ s (e : kept) es;
    GEQ _ _ -> elim_eqs_main is occ s (e : kept) es;
    EQ p r ->
      (case choose_var occ is p of {
        Nothing ->
          elim_eqs_main is occ s
            (if equal_linear_poly p zero_linear_poly &&
                  equal_int (fst (quotient_of r)) zero_int
              then kept else e : kept)
            es;
        Just x -> elim_eqs_main is occ (solve_eq x p r : s) kept es;
      });
  });

upd_solved :: [(Nat, (Linear_poly, Rat))] -> (Nat -> Rat) -> Nat -> Rat;
upd_solved [] v = v;
upd_solved ((x, (q, d)) : s) v =
  upd_solved s (fun_upd v x (plus_rat (valuate q v) d));

occ_count :: [Constraint] -> Nat -> Nat;
occ_count cs =
  let {
    t = fold (\ c ->
               fold (\ x t -> insert x (case lookup t x of {
 Nothing -> one_nat;
 Just a -> suc a;
                                       })
                                t)
                 (vars_list (constraint_polya c)))
          cs empty;
  } in (\ x -> (case lookup t x of {
                 Nothing -> zero_nat;
                 Just n -> n;
               }));

elim_eqs ::
  Set Nat ->
    [Constraint] -> [Constraint] -> ([Constraint], (Nat -> Rat) -> Nat -> Rat);
elim_eqs is eqs ineqs =
  (case elim_eqs_main is (occ_count (eqs ++ ineqs)) [] [] eqs of {
    (s, kept) -> (map (apply_subs s) (kept ++ ineqs), upd_solved s);
  });

preprocess_elim_eqs ::
  Int_vars -> [Constraint] -> ([Constraint], (Nat -> Rat) -> Nat -> Rat);
preprocess_elim_eqs i cs =
  (if all_int_vars i then (cs, id)
    else (case extract_eqs cs of {
           (eqs, ineqs) -> (case elim_eqs (int_vars_set i) eqs ineqs of {
                             (csa, a) -> (remove_const_constraints csa, a);
                           });
         }));

mixed_cs_solver_sel ::
  Simplex_configuration ->
    Eq_preprocess -> [Constraint] -> Int_vars -> Maybe (Nat -> Rat);
mixed_cs_solver_sel cfg flag cs is =
  (case flag of {
    Preprocess_Eqs ->
      (case preprocess_elim_eqs is cs of {
        (csa, upd) -> map_option upd (mixed_cs_main_solver_sel cfg csa is);
      });
    No_Preprocess -> mixed_cs_main_solver_sel cfg cs is;
  });

mixed_cs_solver ::
  forall a.
    (Lira_solver_config a) => a -> [Constraint] ->
                                     Int_vars -> Maybe (Nat -> Rat);
mixed_cs_solver c = (case lira_solver_cfg c of {
                      (a, b) -> mixed_cs_solver_sel a b;
                    });

split_leaf ::
  forall a.
    (Lira_solver_config a) => a -> Int_vars ->
                                     [Constraint] ->
                                       [Pbnd] -> Maybe (Nat -> Rat);
split_leaf c is acc [] = mixed_cs_solver c acc is;
split_leaf c is acc (b : bs) =
  (case pb_ne b of {
    [] -> split_leaf c is (emit b ++ acc) bs;
    d : ds ->
      let {
        b1 = set_ne ds b;
      } in (if excl b1 d then split_leaf c is acc (b1 : bs)
             else (case (case split_lo b1 d of {
                          Nothing -> Nothing;
                          Just b2 -> split_leaf c is acc (b2 : bs);
                        })
                    of {
                    Nothing -> (case split_hi b1 d of {
                                 Nothing -> Nothing;
                                 Just b3 -> split_leaf c is acc (b3 : bs);
                               });
                    Just a -> Just a;
                  }));
  });

cnf_disj :: forall a. [[a]] -> [[a]] -> [[a]];
cnf_disj f1 f2 = concatMap (\ c1 -> map (\ a -> c1 ++ a) f2) f1;

lit_of_arith_atom :: forall a. Bool -> Constraint -> Literal (Mia_atom a);
lit_of_arith_atom False c = Neg (ArithAtom c);
lit_of_arith_atom True c = Pos (ArithAtom c);

lit_of_bool_atom :: forall a. Bool -> a -> Literal (Mia_atom a);
lit_of_bool_atom False x = Neg (BoolAtom x);
lit_of_bool_atom True x = Pos (BoolAtom x);

to_cnf :: forall a. Mia_formula a -> [[Literal (Mia_atom a)]];
to_cnf (Lit b c) = [[lit_of_arith_atom b c]];
to_cnf (BVar b x) = [[lit_of_bool_atom b x]];
to_cnf (Conj fs) = concatMap to_cnf fs;
to_cnf (Disj fs) = foldr (cnf_disj . to_cnf) fs [[]];

backtrack_split ::
  forall a b c.
    [Annotated_lit a b c] -> ([Annotated_lit a b c], [Annotated_lit a b c]);
backtrack_split [] = ([], []);
backtrack_split (Propagated l p : mlits) =
  apfst (\ a -> Propagated l p : a) (backtrack_split mlits);
backtrack_split (Decided l : mlits) = ([], Decided l : mlits);

lit_of :: forall a b. Annotated_lit a a b -> a;
lit_of (Decided l) = l;
lit_of (Propagated l uu) = l;

lits_of ::
  forall a b.
    (Eq a,
      Eq b) => Set (Annotated_lit (Literal a) (Literal a) b) -> Set (Literal a);
lits_of ls = image lit_of ls;

uminus_literal :: forall a. Literal a -> Literal a;
uminus_literal l = (if is_pos l then Neg else Pos) (atm_of l);

is_unit_clause_code ::
  forall a b.
    (Ceq a, Ccompare a, Eq a, Set_impl a,
      Eq b) => [Literal a] ->
                 [Annotated_lit (Literal a) (Literal a) b] -> Maybe (Literal a);
is_unit_clause_code l m =
  (case filter (\ a -> not (member (atm_of a) (image atm_of (lits_of (set m)))))
          l
    of {
    [] -> Nothing;
    [a] ->
      (if all (\ c -> member (uminus_literal c) (lits_of (set m))) (remove1 a l)
        then Just a else Nothing);
    _ : _ : _ -> Nothing;
  });

is_unit_clause ::
  forall a b.
    (Ceq a, Ccompare a, Eq a, Set_impl a,
      Eq b) => [Literal a] ->
                 [Annotated_lit (Literal a) (Literal a) b] -> Maybe (Literal a);
is_unit_clause l m = is_unit_clause_code l m;

find_first_unit_clause ::
  forall a b.
    (Ceq a, Ccompare a, Eq a, Set_impl a,
      Eq b) => [[Literal a]] ->
                 [Annotated_lit (Literal a) (Literal a) b] ->
                   Maybe (Literal a, [Literal a]);
find_first_unit_clause (a : l) m = (case is_unit_clause a m of {
                                     Nothing -> find_first_unit_clause l m;
                                     Just la -> Just (la, a);
                                   });
find_first_unit_clause [] uu = Nothing;

find_first_unused_var ::
  forall a. (Eq a) => [[Literal a]] -> Set (Literal a) -> Maybe (Literal a);
find_first_unused_var (a : l) m =
  (case find (\ lit ->
               not (member lit m) && not (member (uminus_literal lit) m))
          a
    of {
    Nothing -> find_first_unused_var l m;
    Just aa -> Just aa;
  });
find_first_unused_var [] uu = Nothing;

dPLL_step ::
  forall a.
    (Ceq a, Ccompare a, Eq a,
      Set_impl a) => ([Annotated_lit (Literal a) (Literal a) ()],
                       [[Literal a]]) ->
                       ([Annotated_lit (Literal a) (Literal a) ()],
                         [[Literal a]]);
dPLL_step =
  (\ (ms, n) ->
    (case find_first_unit_clause n ms of {
      Nothing ->
        (if any (all (\ c -> member (uminus_literal c) (lits_of (set ms)))) n
          then (case backtrack_split ms of {
                 (_, []) -> (ms, n);
                 (_, l : m) ->
                   (Propagated (uminus_literal (lit_of l)) () : m, n);
               })
          else (case find_first_unused_var n (lits_of (set ms)) of {
                 Nothing -> (ms, n);
                 Just a -> (Decided a : ms, n);
               }));
      Just (l, _) -> (Propagated l () : ms, n);
    }));

mapping_impl_poly_key :: Phantom Poly_key Mapping_impla;
mapping_impl_poly_key = Phantom Mapping_RBT;

decide_mia_formula_main ::
  forall a.
    (Lira_solver_config a) => a -> Int_vars ->
                                     Mapping Nat Bool ->
                                       Mapping Poly_key Pbnd ->
 [Poly_key] -> [Kformula] -> Maybe (Nat -> Rat, Nat -> Bool);
decide_mia_formula_main c is bm cm ks [] =
  map_option (\ w -> (w, (\ b -> lookupb bm b == Just True)))
    (split_leaf c is [] (map (\ k -> the (lookupb cm k)) ks));
decide_mia_formula_main c is bm cm ks (KConj gs : fs) =
  decide_mia_formula_main c is bm cm ks (gs ++ fs);
decide_mia_formula_main c is bm cm ks (KDisj gs : fs) =
  decide_mia_formula_disj c is bm cm ks gs fs;
decide_mia_formula_main c is bm cm ks (KBVar pol b : fs) =
  (case add_bvar pol b bm of {
    Nothing -> Nothing;
    Just bma -> decide_mia_formula_main c is bma cm ks fs;
  });
decide_mia_formula_main c is bm cm ks (KLit k p i r d : fs) =
  (case add_lit k p i r d cm ks of {
    Nothing -> Nothing;
    Just (cma, ksa) -> decide_mia_formula_main c is bm cma ksa fs;
  });

decide_mia_formula_disj ::
  forall a.
    (Lira_solver_config a) => a -> Int_vars ->
                                     Mapping Nat Bool ->
                                       Mapping Poly_key Pbnd ->
 [Poly_key] -> [Kformula] -> [Kformula] -> Maybe (Nat -> Rat, Nat -> Bool);
decide_mia_formula_disj c is bm cm ks [] fs = Nothing;
decide_mia_formula_disj c is bm cm ks (g : gs) fs =
  (case decide_mia_formula_main c is bm cm ks (g : fs) of {
    Nothing -> decide_mia_formula_disj c is bm cm ks gs fs;
    Just a -> Just a;
  });

decide_mia_formula ::
  forall a.
    (Lira_solver_config a) => a -> [Nat] ->
                                     Mia_formula Nat ->
                                       Maybe (Nat -> Rat, Nat -> Bool);
decide_mia_formula c is f =
  let {
    ii = int_vars_of_list is;
    i = int_vars_set ii;
  } in decide_mia_formula_main c ii
         (mapping_empty (of_phantom mapping_impl_nat))
         (mapping_empty (of_phantom mapping_impl_poly_key)) []
         [to_kf i (tighten_mf i f)];

mia_T_solver ::
  forall a.
    (Lira_solver_config a) => a -> [Nat] ->
                                     [Literal (Mia_atom Nat)] ->
                                       Maybe (Nat -> Rat, Nat -> Bool);
mia_T_solver c is = (\ ms -> decide_mia_formula c is (Conj (map lit_to_mf ms)));

dPLL_T_step ::
  forall a.
    (Ceq a, Ccompare a, Eq a,
      Set_impl a) => ([Literal a] -> Bool) ->
                       ([Annotated_lit (Literal a) (Literal a) ()],
                         [[Literal a]]) ->
                         ([Annotated_lit (Literal a) (Literal a) ()],
                           [[Literal a]]);
dPLL_T_step t_solver =
  (\ (ms, n) ->
    (case dPLL_step (ms, n) of {
      (msa, na) ->
        (if (msa, na) == (ms, n)
          then (if t_solver (map lit_of ms) then (ms, n)
                 else (case backtrack_split ms of {
                        (_, []) -> (ms, n);
                        (_, l : m) ->
                          (Propagated (uminus_literal (lit_of l)) () : m, n);
                      }))
          else (msa, na));
    }));

dPLL_T_partial ::
  forall a.
    (Ceq a, Ccompare a, Eq a,
      Set_impl a) => ([Literal a] -> Bool) ->
                       ([Annotated_lit (Literal a) (Literal a) ()],
                         [[Literal a]]) ->
                         ([Annotated_lit (Literal a) (Literal a) ()],
                           [[Literal a]]);
dPLL_T_partial t_solver s =
  let {
    sa = dPLL_T_step t_solver s;
  } in (if sa == s then s else dPLL_T_partial t_solver sa);

dpll_mia ::
  forall a.
    (Lira_solver_config a) => a -> [Nat] ->
                                     Mia_formula Nat ->
                                       Maybe (Nat -> Rat, Nat -> Bool);
dpll_mia c is f =
  let {
    n = to_cnf f;
  } in (case dPLL_T_partial (\ ms -> not (is_none (mia_T_solver c is ms)))
               ([], n)
         of {
         (m, _) ->
           let {
             ms = map lit_of m;
           } in (if all (any (membera ms)) n then mia_T_solver c is ms
                  else Nothing);
       });

dpll_mia_export ::
  Eq_preprocess -> [Nat] -> Mia_formula Nat -> Maybe (Nat -> Rat, Nat -> Bool);
dpll_mia_export = dpll_mia;

integers_of_rat :: Rat -> (Integer, Integer);
integers_of_rat r = (case quotient_of r of {
                      (a, b) -> (integer_of_int a, integer_of_int b);
                    });

rat_of_integers :: Integer -> Integer -> Rat;
rat_of_integers a b =
  divide_rat (of_int (Int_of_integer a)) (of_int (Int_of_integer b));

}
