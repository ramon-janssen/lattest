{-# LANGUAGE BlockArguments #-}
module Test.Lattest.Model.TransitionSemantics
  ( ifqTests
  )
  where
import Lattest.Model.Alphabet (IOAct(..), Suspended (..), SymInteract (..), IOSymInteract, SymGuard, GateValue (..), InputAttempt (..))
import Lattest.Model.BoundedMonad
import Lattest.Model.StandardAutomata (automaton, nonDetConcTransFromMRel, nonDetSymTransFromMRel, interpretQuiescentConcreteFree, interpretSTSQuiescentFree, interpretInputAttemptConcreteFree, interpretSTSInputAttemptFree)
import Lattest.Model.Automaton (after, AutIntrpr (..), IntrpState (..), IOAfter (..))
import Test.HUnit.Base
import Lattest.Model.Symbolic.Expr (Type(..), Variable (..), noAssignment, sTrue, VarModel, int, emptyValuation, sVar, (.<), (.>), sFalse)
import Data.Some (Some(..))

ifqTests :: Test
ifqTests = TestList [quiescenceTests, inputfailureTests]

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

inputfailureTests :: Test
inputfailureTests = TestList
  [ ltsConjunctionIFTest
  , ltsDisjunctionIFTest
  , stsConjunctionIFTest
  , stsDisjunctionIFTest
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

alphabet :: [IOAct Int Int]
alphabet = [In 1, In 2, Out 2, Out 3]
expectQuiescentAfterIn1 :: [(ABCD, IOAct Int Int, FreeLattice ABCD)] -> Expected -> IO ()
expectQuiescentAfterIn1 switches ex =
  let syn = automaton (atom A) alphabet (nonDetConcTransFromMRel switches)
      intrpr = interpretQuiescentConcreteFree syn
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
      intrpr = interpretSTSQuiescentFree syn initial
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


-- Like quiescence, input-failure works on the atom level.
-- For example, if in a conjunction one branch accepts an input and the other rejects it,
-- then the inputattempt is rejected, regardless of whether it succeeds or fails:
-- neither option is accepted by both of the branches.
data ExpectIF = OneThenTwoFails | OneThenTwoSucceeds (FreeLattice ABCD) | OneThenTwoImpossible | OneThenTwoFailsOrSucceeds (FreeLattice ABCD)

ltsConjunctionIFTest :: Test
ltsConjunctionIFTest = TestCase do
  let switchBothOut =
        [ (A, In 1, atom B /\ atom C)
        , (B, Out 1, atom D)
        , (C, Out 2, atom D)
        ]
      switchBothOne =
        [ (A, In 1, atom B /\ atom C)
        , (B, In 1, atom D)
        , (C, In 1, atom D)
        ]
      switchBothTwo =
        [ (A, In 1, atom B /\ atom C)
        , (B, In 2, atom D)
        , (C, In 2, atom D)
        ]
      switchOneAndTwo =
        [ (A, In 1, atom B /\ atom C)
        , (B, In 1, atom D)
        , (C, In 2, atom D)
        ]
      switchTwoAndForbidden =
        [ (A, In 1, atom B /\ atom C)
        , (B, In 2, forbidden)
        , (C, In 2, atom D)
        ]
  expectIF switchBothOut     OneThenTwoFails
  expectIF switchBothOne     OneThenTwoFails
  expectIF switchBothTwo   $ OneThenTwoSucceeds (atom D)
  expectIF switchOneAndTwo $ OneThenTwoSucceeds (atom D) -- the attempt from B goes to underspecified
  expectIF switchTwoAndForbidden $ OneThenTwoSucceeds forbidden

ltsDisjunctionIFTest :: Test
ltsDisjunctionIFTest = TestCase do
  let switchBothOut =
        [ (A, In 1, atom B \/ atom C)
        , (B, Out 1, atom D)
        , (C, Out 2, atom D)
        ]
      switchBothOne =
        [ (A, In 1, atom B \/ atom C)
        , (B, In 1, atom D)
        , (C, In 1, atom D)
        ]
      switchBothTwo =
        [ (A, In 1, atom B \/ atom C)
        , (B, In 2, atom D)
        , (C, In 2, atom D)
        ]
      switchOneAndTwo =
        [ (A, In 1, atom B \/ atom C)
        , (B, In 1, atom D)
        , (C, In 2, atom D)
        ]
      switchTwoAndForbidden =
        [ (A, In 1, atom B \/ atom C)
        , (B, In 2, forbidden)
        , (C, In 2, atom D)
        ]
  expectIF switchBothOut     OneThenTwoFails
  expectIF switchBothOne     OneThenTwoFails
  expectIF switchBothTwo   $ OneThenTwoSucceeds (atom D)
  -- TODO: this shows that the setup is kinda weird; these two things mean the same thing right now
  expectIF switchOneAndTwo $ OneThenTwoFailsOrSucceeds underspecified
  expectIF switchOneAndTwo   OneThenTwoFails
  expectIF switchTwoAndForbidden $ OneThenTwoSucceeds (atom D)

stsConjunctionIFTest :: Test
stsConjunctionIFTest = TestCase do
  let switchBothOut =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (Out 1) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchBothOne =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchBothTwo =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchOneAndTwo =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchOneAndTwo' =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B))
        , (B, SymInteract (In 2) [Some x], atom (sVar x .< 3, noAssignment, D) /\ atom (sVar x .> 2, noAssignment, D))
        ]
      switchTwoAndForbidden =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 2) [Some x], forbidden)
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchTwoAndFalse =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) /\ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 2) [Some x], atom (sFalse, noAssignment, D))
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
  expectIFSTS switchBothOut     OneThenTwoFails
  expectIFSTS switchBothOne     OneThenTwoFails
  expectIFSTS switchBothTwo   $ OneThenTwoSucceeds (atom D)
  expectIFSTS switchOneAndTwo $ OneThenTwoSucceeds (atom D)
  expectIFSTS switchOneAndTwo'  $ OneThenTwoSucceeds (atom D)
  expectIFSTS switchTwoAndForbidden $ OneThenTwoSucceeds forbidden
  expectIFSTS switchTwoAndFalse     $ OneThenTwoSucceeds (atom D)

stsDisjunctionIFTest :: Test
stsDisjunctionIFTest = TestCase do
  let switchBothOut =
        [ (A, SymInteract (In  1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (Out 1) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (Out 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchBothOne =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchBothTwo =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchOneAndTwo =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, D))
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchOneAndTwo' =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B))
        , (B, SymInteract (In 2) [Some x], atom (sVar x .< 3, noAssignment, D) \/ atom (sVar x .> 2, noAssignment, D))
        ]
      switchTwoAndForbidden =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 2) [Some x], forbidden)
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
      switchTwoAndFalse =
        [ (A, SymInteract (In 1) [Some x], atom (sTrue, noAssignment, B) \/ atom (sTrue, noAssignment, C))
        , (B, SymInteract (In 2) [Some x], atom (sFalse, noAssignment, D))
        , (C, SymInteract (In 2) [Some x], atom (sTrue, noAssignment, D))
        ]
  expectIFSTS switchBothOut     OneThenTwoFails
  expectIFSTS switchBothOne     OneThenTwoFails
  expectIFSTS switchBothTwo   $ OneThenTwoSucceeds (atom D)
  expectIFSTS switchOneAndTwo $ OneThenTwoFailsOrSucceeds underspecified
  expectIFSTS switchOneAndTwo   OneThenTwoFails
  expectIFSTS switchOneAndTwo'  OneThenTwoFails
  expectIFSTS switchTwoAndForbidden $ OneThenTwoSucceeds (atom D)
  expectIFSTS switchTwoAndFalse     $ OneThenTwoFailsOrSucceeds underspecified

expectIF :: [(ABCD, IOAct Int Int, FreeLattice ABCD)] -> ExpectIF -> IO ()
expectIF switches ex = do
  let syn = automaton (atom A) alphabet (nonDetConcTransFromMRel switches)
      intrpr = interpretInputAttemptConcreteFree syn
      intrprIn1 = after intrpr (In $ InputAttempt (1, True))
      intrprIn1In2Succ = after intrprIn1 (In $ InputAttempt (2, True))
      intrprIn1In2Fail = after intrprIn1 (In $ InputAttempt (2, False))
  case ex of
    -- how to express acceptance or rejection of a successful or failed input attempt?
    -- A succes that should be rejected leads to underspecified
    -- A failure that should be rejected leads to forbidden
    -- A succes that should be accepted leads to some state
    -- A failure that should be accepted leads to underspecified
    OneThenTwoFails -> do
      assertEqual "Success shouldn't be accepted" underspecified (stateConf intrprIn1In2Succ)
      assertEqual "Failure should be accepted"    underspecified (stateConf intrprIn1In2Fail)
    OneThenTwoSucceeds m -> do
      assertEqual "Success should be accepted" m (stateConf intrprIn1In2Succ)
      assertEqual "Failure shouldn't be accepted" forbidden (stateConf intrprIn1In2Fail)
    OneThenTwoImpossible -> do
      assertEqual "Success shouldn't be accepted: Impossible" underspecified (stateConf intrprIn1In2Succ)
      assertEqual "Failure shouldn't be accepted: Impossible" forbidden (stateConf intrprIn1In2Fail)
    OneThenTwoFailsOrSucceeds m -> do
      assertEqual "Success should be accepted: both" m (stateConf intrprIn1In2Succ)
      assertEqual "Failure should be accepted: both" underspecified (stateConf intrprIn1In2Fail)

expectIFSTS :: [(ABCD, IOSymInteract Int Int, FreeLattice (SymGuard, VarModel, ABCD))] -> ExpectIF -> IO ()
expectIFSTS switches ex = do
  let syn = automaton (atom A) (map (`SymInteract` [Some x]) alphabet) (nonDetSymTransFromMRel switches)
      initial = emptyValuation
      intrpr = interpretSTSInputAttemptFree syn initial
  intrprIn1 <- ioAfter intrpr (GateValue (In $ InputAttempt (1, True)) [int 1])
  intrprIn1In2Succ <- ioAfter intrprIn1 (GateValue (In $ InputAttempt (2, True)) [int 1])
  intrprIn1In2Fail <- ioAfter intrprIn1 (GateValue (In $ InputAttempt (2, False)) [int 1])
  case ex of
    OneThenTwoFails -> do
      assertEqual "Success shouldn't be accepted" underspecified (stateConf intrprIn1In2Succ)
      assertEqual "Failure should be accepted"    underspecified (stateConf intrprIn1In2Fail)
    OneThenTwoSucceeds m -> do
      assertEqual "Success should be accepted" (flip IntrpState emptyValuation <#> m) (stateConf intrprIn1In2Succ)
      assertEqual "Failure shouldn't be accepted" forbidden (stateConf intrprIn1In2Fail)
    OneThenTwoImpossible -> do
      assertEqual "Success shouldn't be accepted: Impossible" underspecified (stateConf intrprIn1In2Succ)
      assertEqual "Failure shouldn't be accepted: Impossible" forbidden (stateConf intrprIn1In2Fail)
    OneThenTwoFailsOrSucceeds m -> do
      assertEqual "Success should be accepted: both" (flip IntrpState emptyValuation <#> m) (stateConf intrprIn1In2Succ)
      assertEqual "Failure should be accepted: both" underspecified (stateConf intrprIn1In2Fail)

