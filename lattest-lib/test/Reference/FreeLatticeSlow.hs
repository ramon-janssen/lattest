{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE DeriveFoldable #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE TypeOperators #-}
module Reference.FreeLatticeSlow (
FreeLatticeSlow(..), IOSTSIntrpFreeSlow, interpretSTSFreeSlow, interpretSTSQuiescentInputAttemptFreeSlow,
)

where

import qualified Lattest.Model.Symbolic.Expr as E


import Algebra.Lattice.Free (Free(..), lowerFree)
import Algebra.Lattice.Levitated(Levitated(..))
import Algebra.Lattice(Lattice)
import qualified Algebra.Lattice as L ((/\), (\/))
import Control.Monad(ap)
import Lattest.Model.BoundedMonad (BoundedConfiguration (..), JoinSemiLattice (..), MeetSemiLattice (..), BooleanConfiguration (..))
import Lattest.Model.Automaton (AutIntrpr, IntrpState (..), STStdest, Intrpr(..), Valuation, interpret, sanityCheckSTS, PropagatesShowAndOrd, AllOrd)
import Lattest.Model.Alphabet (IOSymInteract, IOGateValue, IOAct, SuspendedIFGateValue)
import Lattest.Exec.Testing (RunTester(..), runSTSTester)
import Lattest.Model.StandardAutomata (STS, IOSTS)


{-|
    Free distributive lattice, or a positive boolean formula, i.e., a boolean formula with conjunctions and disjunctions over atomic propositions. The two elements 'top' and 'bot' can be interpreted as true and false.
    Behaviourally, this is equivalent to `FreeLattice`, but the size is not bounded by the normal form.
    This makes it less efficient when repeatedly applying operators, especially 'fmap' and monadic bind '>>='.
-}
newtype FreeLatticeSlow a = FreeLatticeSlow (Levitated (Free a)) deriving (Eq, Functor, Foldable, Lattice)

deriving instance Ord a => Ord (FreeLatticeSlow a)
deriving instance Ord a => Ord (Free a)

{-
-- Conjunction and disjunction on free distributive lattices.
-- note: this is already imlpemented by the JoinSemiLattice instance
(\/) :: FreeLatticeSlow a -> FreeLatticeSlow a -> FreeLatticeSlow a
(\/) = (L.\/)

-- | Conjunction on free distributive lattices.
(/\) :: FreeLatticeSlow a -> FreeLatticeSlow a -> FreeLatticeSlow a
(/\) = (L./\)
-}

{-|
    An FreeLatticeSlow as a state configuration means an automaton is in a state configuration of disjunctions (non-determinism) and conjunctions over states,
    where state configurations top and bottom, or true and false, indicate underspecified and forbidden configurations, respectively.
-}
instance BoundedConfiguration FreeLatticeSlow where
    isForbidden (FreeLatticeSlow Bottom) = True
    isForbidden _ = False
    isUnderspecified (FreeLatticeSlow Top) = True
    isUnderspecified _ = False
    forbidden = FreeLatticeSlow Bottom
    underspecified = FreeLatticeSlow Top

instance Applicative FreeLatticeSlow where
    pure = FreeLatticeSlow . Levitate . Var
    (<*>) = ap

instance Monad FreeLatticeSlow where
    (FreeLatticeSlow Bottom) >>= _ = FreeLatticeSlow Bottom
    (FreeLatticeSlow Top) >>= _ = FreeLatticeSlow Top
    (FreeLatticeSlow (Levitate x)) >>= f = lowerFree f x

instance Show a => Show (FreeLatticeSlow a) where
    show (FreeLatticeSlow Top) = "⊤"
    show (FreeLatticeSlow Bottom) = "⊥"
    show (FreeLatticeSlow (Levitate a)) = show' a
        where
        show' (Var a') = show a'
        show' (x :\/: y) = "(" ++ show' x ++ " ∨ " ++ show' y ++ ")"
        show' (x :/\: y) = "(" ++ show' x ++ " ∧ " ++ show' y ++ ")"

instance JoinSemiLattice (FreeLatticeSlow a) where
    (\/) = (L.\/) -- it should be possible to generalize this to arbitrary instances, see remark below the JoinSemiLattice class itself

instance MeetSemiLattice (FreeLatticeSlow a) where
    (/\) = (L./\) -- it should be possible to generalize this to arbitrary instances, see remark below the JoinSemiLattice class itself

instance BooleanConfiguration FreeLatticeSlow where
    asExpr (FreeLatticeSlow Top) = E.sTrue
    asExpr (FreeLatticeSlow Bottom) = E.sFalse
    asExpr (FreeLatticeSlow (Levitate a)) = asExpr' a
        where
        asExpr' (Var a') = a'
        asExpr' (x :\/: y) = asExpr' x E..|| asExpr' y
        asExpr' (x :/\: y) = asExpr' x E..&& asExpr' y
    asBool (FreeLatticeSlow Top) = True
    asBool (FreeLatticeSlow Bottom) = False
    asBool (FreeLatticeSlow (Levitate a)) = asBool' a
        where
        asBool' (Var a') = a'
        asBool' (x :\/: y) = asBool' x || asBool' y
        asBool' (x :/\: y) = asBool' x && asBool' y

instance Traversable FreeLatticeSlow where
  sequenceA (FreeLatticeSlow Bottom)       = pure $ FreeLatticeSlow Bottom
  sequenceA (FreeLatticeSlow Top)          = pure $ FreeLatticeSlow Top
  sequenceA (FreeLatticeSlow (Levitate a)) = FreeLatticeSlow . Levitate <$> sequenceA a

instance PropagatesShowAndOrd FreeLatticeSlow

data STSFreeSlow
type IOSTSIntrpFreeSlow loc i o = AutIntrpr STSFreeSlow loc i o
instance Intrpr STSFreeSlow where
  type Q STSFreeSlow loc = IntrpState loc
  type T STSFreeSlow  i o = IOSymInteract i o
  type Act STSFreeSlow i o = IOGateValue i o
  type Tdest STSFreeSlow = STStdest
  type M STSFreeSlow = FreeLatticeSlow

instance RunTester STSFreeSlow where
  runTester intrpr
    | not (sanityCheckSTS intrpr) = error "check failed"
    | otherwise = runSTSTester intrpr

interpretSTSFreeSlow :: (AllOrd loc i o, g ~ IOAct i o) => STS FreeLatticeSlow loc g -> Valuation -> IOSTSIntrpFreeSlow loc i o
interpretSTSFreeSlow sts initialValuation = interpret sts (`IntrpState` initialValuation)

data STSSuspIFFreeSlow
type SuspInputAttemptSTSIntrpFreeSlow loc i o = AutIntrpr STSSuspIFFreeSlow loc i o
instance Intrpr STSSuspIFFreeSlow where
  type Q STSSuspIFFreeSlow loc = IntrpState loc
  type T STSSuspIFFreeSlow  i o = IOSymInteract i o
  type Act STSSuspIFFreeSlow i o = SuspendedIFGateValue i o
  type Tdest STSSuspIFFreeSlow = STStdest
  type M STSSuspIFFreeSlow = FreeLatticeSlow

instance RunTester STSSuspIFFreeSlow where
  runTester intrpr
    | not (sanityCheckSTS intrpr) = error "check failed"
    | otherwise = runSTSTester intrpr


interpretSTSQuiescentInputAttemptFreeSlow :: (AllOrd loc i o) => IOSTS FreeLatticeSlow loc i o -> Valuation -> SuspInputAttemptSTSIntrpFreeSlow loc i o
interpretSTSQuiescentInputAttemptFreeSlow sts initialValuation = interpret sts (`IntrpState` initialValuation)

