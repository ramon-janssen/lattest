{-# LANGUAGE BlockArguments #-}
module Test.Lattest.Model.TransitionSemantics
  ( quiescenceTests
  )
  where
import Lattest.Model.Alphabet (IOAct(..), Suspended (..))
import Lattest.Model.BoundedMonad
import Lattest.Model.StandardAutomata (automaton, nonDetConcTransFromMRel, interpretQuiescentConcrete)
import Lattest.Model.Automaton (after, AutIntrpr (..))
import Test.HUnit.Base

-- Quiescence is, at the atom level, allowed if no outputs are allowed.
-- This does not translate to the same property at the lattice level,
-- e.g. 'A /\ B' only accepts quiescence if both A and B accept quiescence,
-- even if 'A /\ B' does not accept any other output.
quiescenceTests :: Test
quiescenceTests = TestList
  [ ltsConjunctionQuiescenceTest
  , ltsDisjunctionQuiescenceTest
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



stsConjunctionQuiescenceTest :: Test
stsConjunctionQuiescenceTest = TestCase do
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
