{-# LANGUAGE BlockArguments #-}
module Test.Lattest.Model.TransitionSemantics
  ( quiescenceTests
  )
  where
import Lattest.Model.Alphabet (IOAct(..), Suspended (..), SymInteract (..), IOSymInteract, SymGuard, GateValue (..))
import Lattest.Model.BoundedMonad
import Lattest.Model.StandardAutomata (automaton, nonDetConcTransFromMRel, interpretQuiescentConcrete, nonDetSymTransFromMRel, interpretSTSQuiescent)
import Lattest.Model.Automaton (after, AutIntrpr (..), IntrpState (..), IOAfter (..))
import Test.HUnit.Base
import Lattest.Model.Symbolic.Expr (Type(..), Variable (..), noAssignment, sTrue, VarModel, Valuation (..), int, emptyValuation, sVar, (.<), (.>))
import Data.Some (Some(..))
import qualified Data.Dependent.Map as DMap

-- Quiescence is, at the atom level, allowed if no outputs are allowed.
-- This does not translate to the same property at the lattice level,
-- e.g. 'A /\ B' only accepts quiescence if both A and B accept quiescence,
-- even if 'A /\ B' does not accept any other output.
quiescenceTests :: Test
quiescenceTests = TestList
  [ ltsConjunctionQuiescenceTest
  , ltsDisjunctionQuiescenceTest
  , stsConjunctionQuiescenceTest
  , stsDisjunctionQuiescenceTest
  ]

data ABCD = A | B | C | D deriving (Eq, Ord, Show)
data Expected = QAllowed (FreeLattice ABCD) | OutAllowed Int (FreeLattice ABCD) | QAndOutAllowed (FreeLattice ABCD) Int (FreeLattice ABCD) | NothingAllowed
ltsConjunctionQuiescenceTest :: Test
ltsConjunctionQuiescenceTest = TestCase do
  let switchBothQuiescent =
        [ (A, In 1, atom B /\ atom C)
        , (B, In 2, atom D)
        , (C, In 2, atom D)
        ]
      switchNeitherQuiescentNoOverlap =
        [ (A, In  1, atom B /\ atom C)
        , (B, Out 2, atom D)
        , (C, Out 3, atom D)
        ]
      switchNeitherQuiescentOverlap =
        [ (A, In  1, atom B /\ atom C)
        , (B, Out 2, atom D)
        , (C, Out 2, atom D)
        ]
      switchOneQuiescent =
        [ (A, In  1, atom B /\ atom C)
        , (B, In  2, atom D)
        , (C, Out 2, atom D)
        ]
  expectQuiescentAfterIn1 switchBothQuiescent (QAllowed $ atom B /\ atom C)
  expectQuiescentAfterIn1 switchNeitherQuiescentNoOverlap NothingAllowed
  expectQuiescentAfterIn1 switchNeitherQuiescentOverlap (OutAllowed 2 $ atom D)
  expectQuiescentAfterIn1 switchOneQuiescent NothingAllowed

ltsDisjunctionQuiescenceTest :: Test
ltsDisjunctionQuiescenceTest = TestCase do
  let switchBothQuiescent =
        [ (A, In 1, atom B \/ atom C)
        , (B, In 2, atom D)
        , (C, In 2, atom D)
        ]
      switchNeitherQuiescentNoOverlap =
        [ (A, In  1, atom B \/ atom C)
        , (B, Out 2, atom D)
        , (C, Out 3, atom D)
        ]
      switchNeitherQuiescentOverlap =
        [ (A, In  1, atom B \/ atom C)
        , (B, Out 2, atom D)
        , (C, Out 2, atom D)
        ]
      switchOneQuiescent =
        [ (A, In  1, atom B \/ atom C)
        , (B, In  2, atom D)
        , (C, Out 2, atom D)
        ]
  expectQuiescentAfterIn1 switchBothQuiescent (QAllowed $ atom B \/ atom C)
  expectQuiescentAfterIn1 switchNeitherQuiescentNoOverlap (OutAllowed 2 $ atom D)
  expectQuiescentAfterIn1 switchNeitherQuiescentOverlap (OutAllowed 2 $ atom D)
  expectQuiescentAfterIn1 switchOneQuiescent (QAndOutAllowed (atom B) 2 (atom D))

alphabet :: [IOAct Int Int]
alphabet = [In 1, In 2, Out 2, Out 3]
expectQuiescentAfterIn1 :: [(ABCD, IOAct Int Int, FreeLattice ABCD)] -> Expected -> IO ()
expectQuiescentAfterIn1 switches ex =
  let syn = automaton (atom A) alphabet (nonDetConcTransFromMRel switches)
      intrpr = interpretQuiescentConcrete syn
      intrprIn1 = after intrpr (In 1)
      intrprIn1Q = after intrprIn1 (Out Quiescence)
      intrprIn1Out n = after intrprIn1 (Out (OutSusp n))
  in case ex of
      QAllowed m -> do
        assertEqual "Quiescence allowed" m (stateConf intrprIn1Q)
        assertEqual "Only quiescence" forbidden (stateConf $ intrprIn1Out 2)
      OutAllowed n m -> do
        assertEqual "Quiescence not allowed" forbidden (stateConf intrprIn1Q)
        assertEqual "Out allowed" m (stateConf $ intrprIn1Out n)
      NothingAllowed -> do
        assertEqual "Quiescence not allowed" forbidden (stateConf intrprIn1Q)
        assertEqual "non-quiescence not allowed" forbidden (stateConf $ intrprIn1Out 2)
      QAndOutAllowed mq n mn -> do
        assertEqual "Quiescence allowed" mq (stateConf intrprIn1Q)
        assertEqual "Out allowed" mn (stateConf $ intrprIn1Out n)
expectQuiescenceAfterIn1STS :: [(ABCD, IOSymInteract Int Int, FreeLattice (SymGuard, VarModel, ABCD))] -> Expected -> IO ()
expectQuiescenceAfterIn1STS switches ex = do
  let syn = automaton (atom A) (map (`SymInteract` [Some x]) alphabet) (nonDetSymTransFromMRel switches)
      initial = emptyValuation
      intrpr = interpretSTSQuiescent syn initial
  intrprIn1 <- ioAfter intrpr (GateValue (In 1) [int 1])
  intrprIn1Q <- ioAfter intrprIn1 (GateValue (Out Quiescence) [])
  intrprIn1Out <- ioAfter intrprIn1 (GateValue (Out (OutSusp 2)) [int 2])
  case ex of
      QAllowed m -> do
        assertEqual "Quiescence allowed" (flip IntrpState emptyValuation <#> m) (stateConf intrprIn1Q)
        assertEqual "Only quiescence" forbidden (stateConf intrprIn1Out)
      OutAllowed _ m -> do
        assertEqual "Quiescence not allowed" forbidden (stateConf intrprIn1Q)
        assertEqual "Out allowed" (flip IntrpState emptyValuation <#> m) (stateConf intrprIn1Out)
      NothingAllowed -> do
        assertEqual "Quiescence not allowed" forbidden (stateConf intrprIn1Q)
        assertEqual "non-quiescence not allowed" forbidden (stateConf intrprIn1Out)
      QAndOutAllowed mq _ mn -> do
        assertEqual "Quiescence allowed" (flip IntrpState emptyValuation <#> mq)(stateConf intrprIn1Q)
        assertEqual "Out allowed" (flip IntrpState emptyValuation <#> mn)(stateConf intrprIn1Out)

x :: Variable Integer
x = InteractionVariable "xvar" IntType
stsConjunctionQuiescenceTest :: Test
stsConjunctionQuiescenceTest = TestCase do
  let switchBothQuiescent =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchBothQuiescent' =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B))
        , (B, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, C) /\ atom (sTrue, noAssignment, D))
        ]
      switchNeitherQuiescentNoOverlap =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (Out 3) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchNeitherQuiescentOverlap =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchNeitherQuiescentOverlap' =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B))
        , (B, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, C) /\ atom (sTrue, noAssignment, D))
        ]
      switchOneQuiescent =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In  2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchDisjointGuards =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (Out 2) [Some x], atom (sVar x .< 2, noAssignment, D))
        , (C, SymInteract (Out 2) [Some x], atom (sVar x .> 1, noAssignment, D))
        ]
      switchDisjointGuards' =
        [ (A, SymInteract (In  1 :: IOAct Int Int) [Some x], atom (sTrue, noAssignment, B))
        , (B, SymInteract (Out 2) [Some x], atom (sVar x .< 2, noAssignment, D) /\ atom (sVar x .> 1, noAssignment, D))
        ]
  expectQuiescenceAfterIn1STS switchBothQuiescent (QAllowed $ atom B /\ atom C)
  expectQuiescenceAfterIn1STS switchNeitherQuiescentOverlap (OutAllowed 2 $ atom D)
  expectQuiescenceAfterIn1STS switchNeitherQuiescentNoOverlap NothingAllowed
  expectQuiescenceAfterIn1STS switchOneQuiescent NothingAllowed
  expectQuiescenceAfterIn1STS switchBothQuiescent' (QAllowed $ atom B)
  expectQuiescenceAfterIn1STS switchNeitherQuiescentOverlap' (OutAllowed 2 $ atom C /\ atom D)
  expectQuiescenceAfterIn1STS switchDisjointGuards NothingAllowed
  expectQuiescenceAfterIn1STS switchDisjointGuards' NothingAllowed


stsDisjunctionQuiescenceTest :: Test
stsDisjunctionQuiescenceTest = TestCase do
  let switchBothQuiescent =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchBothQuiescent' =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B))
        , (B, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, C) \/ atom (sTrue, noAssignment, D))
        ]
      switchNeitherQuiescentNoOverlap =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (Out 3) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchNeitherQuiescentOverlap =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchNeitherQuiescentOverlap' =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B))
        , (B, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, C) \/ atom (sTrue, noAssignment, D))
        ]
      switchOneQuiescent =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In  2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchDisjointGuards =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (Out 2) [Some x], atom (sVar x .< 2, noAssignment, A))
        , (C, SymInteract (Out 2) [Some x], atom (sVar x .> 1, noAssignment, D))
        ]
      switchDisjointGuards' =
        [ (A, SymInteract (In  1 :: IOAct Int Int) [Some x], atom (sTrue, noAssignment, B))
        , (B, SymInteract (Out 2) [Some x], atom (sVar x .< 2, noAssignment, D) \/ atom (sVar x .> 1, noAssignment, D))
        ]
  expectQuiescenceAfterIn1STS switchBothQuiescent (QAllowed $ atom B \/ atom C)
  expectQuiescenceAfterIn1STS switchBothQuiescent' (QAllowed $ atom B)
  expectQuiescenceAfterIn1STS switchNeitherQuiescentOverlap (OutAllowed 2 $ atom D)
  expectQuiescenceAfterIn1STS switchNeitherQuiescentNoOverlap (OutAllowed 2 $ atom D)
  expectQuiescenceAfterIn1STS switchOneQuiescent (QAndOutAllowed (atom B) 2 (atom D))
  expectQuiescenceAfterIn1STS switchNeitherQuiescentOverlap' (OutAllowed 2 $ atom C \/ atom D)
  expectQuiescenceAfterIn1STS switchDisjointGuards (OutAllowed 2 (atom D))
  expectQuiescenceAfterIn1STS switchDisjointGuards' (OutAllowed 2 (atom D))

