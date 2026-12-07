{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE QuasiQuotes #-}

module Test.Lattest.Model.StandardAutomata (
IF(..),
OF(..),
StateF(..),
sf,
IG(..),
OG(..),
sg,
testSpecF,
testPrintSpecF,
testSpecG,
testSpecGQuiescent,
testExponentialNonDeterminism
)
where

import Prelude hiding (take)
import Test.HUnit
import qualified Text.RawString.QQ as QQ

import Lattest.Model.Automaton(AutSyntax, after, afters, stateConf, automaton, prettyPrint)
import Lattest.Model.StandardAutomata(nonDetConcTransFromMRel, interpretConcreteFree, interpretQuiescentConcreteFree)
import Lattest.Model.Alphabet(IOAct(..), asSuspended, δ)
import Lattest.Model.BoundedMonad((/\), (\/), atom, top, bot)
import qualified Lattest.Model.BoundedMonad as BM (FreeLattice(..), disjunction)
import qualified Data.Map as Map (Map)
import qualified Data.Set as Set

data IF = A | B deriving (Show, Eq, Ord)
data OF = X | Y deriving (Show, Eq, Ord)
data StateF = Q0f | Q1f | Q2f deriving (Show, Eq, Ord)
x :: IOAct i OF
x = Out X
y :: IOAct i OF
y = Out Y
af :: IOAct IF o
af = In A
bf :: IOAct IF o
bf = In B
q0f :: BM.FreeLattice StateF
q0f = atom Q0f
q1f :: BM.FreeLattice StateF
q1f = atom Q1f
q2f :: BM.FreeLattice StateF
q2f = atom Q2f
menuf :: [IOAct IF OF]
menuf = [af, bf, x, y]
tf :: StateF -> Map.Map (IOAct IF OF) (BM.FreeLattice ((), StateF))
tf = nonDetConcTransFromMRel
    [(Q0f, af, q0f /\ (q1f \/ q2f))
    ,(Q0f, x, q0f)
    ,(Q0f, y, q0f)
    ,(Q1f, x, top) -- TODO: this is an output to top transition; which doesn't pass the sanity check. The tests that run this model should use runLTSTester instead of runTester.
    ,(Q2f, bf, q0f)
    ,(Q2f, y, q2f)
    ]
sf :: AutSyntax BM.FreeLattice StateF (IOAct IF OF) ()
sf = automaton q0f menuf tf

testSpecF :: Test
testSpecF = TestCase $ do
    let rf = interpretConcreteFree sf
    assertEqual "sf after ?A !X" q0f (stateConf $ rf `after` af `after` x)
    assertEqual "sf after ?A !Y" (q0f /\ q2f) (stateConf $ rf `after` af `after` y)
    assertEqual "sf after ?A ?A" (q0f /\ (q1f \/ q2f)) (stateConf $ rf `after` af `after` af)
    assertEqual "sf after ?A ?B" top (stateConf $ rf `after` af `after` bf)

testPrintSpecF :: Test
testPrintSpecF = TestCase $ assertBool failureMessage (expected == actual) -- no assertEquals to avoid printing the unreadable ascii-escaped variant of the tested unicode strings 
    where
    failureMessage = "print of sf does not match, expected:" ++ expected ++ "but received:" ++ actual
    actual = "\n" ++ prettyPrint sf ++ "\n" -- newlines before and after to match those of the "expected" below.
    -- fancy quasiquotes to allow direct copy-pasting of the printed expected string into the source code below. With newline at start and end for readability.
    expected = [QQ.r|
initial location configuration: Q0f
locations: Q0f, Q1f, Q2f
transitions:
Q0f  ――?A⟶  ((),Q0f) ∧ (((),Q1f) ∨ ((),Q2f))
Q0f  ――?B⟶  ⊤
Q0f  ――!X⟶  ((),Q0f)
Q0f  ――!Y⟶  ((),Q0f)
Q1f  ――?A⟶  ⊤
Q1f  ――?B⟶  ⊤
Q1f  ――!X⟶  ⊤
Q1f  ――!Y⟶  ⊥
Q2f  ――?A⟶  ⊤
Q2f  ――?B⟶  ((),Q0f)
Q2f  ――!X⟶  ⊥
Q2f  ――!Y⟶  ((),Q2f)
|]

data IG = A2 | B2 | On | Take deriving (Show, Eq, Ord)
data OG = C | T | CM | TM deriving (Show, Eq, Ord)
data StateG = Q0g | Q1g | Q2g | Q3g | Q4g | Q5g | Q6g | Q7g | Q8g | Q9g | Q10g deriving (Show, Eq, Ord)

c :: IOAct i OG
c = Out C
t :: IOAct i OG
t = Out T
cm :: IOAct i OG
cm = Out CM
tm :: IOAct i OG
tm = Out TM
ag :: IOAct IG o
ag = In A2
bg :: IOAct IG o
bg = In B2
on :: IOAct IG o
on = In On
take :: IOAct IG o
take = In Take
menug :: [IOAct IG OG]
menug = [c, t, cm, tm, ag, bg, on, take]

q0g :: BM.FreeLattice StateG
q0g = atom Q0g
q1g :: BM.FreeLattice StateG
q1g = atom Q1g
q2g :: BM.FreeLattice StateG
q2g = atom Q2g
q3g :: BM.FreeLattice StateG
q3g = atom Q3g
q4g :: BM.FreeLattice StateG
q4g = atom Q4g
q5g :: BM.FreeLattice StateG
q5g = atom Q5g
q6g :: BM.FreeLattice StateG
q6g = atom Q6g
q7g :: BM.FreeLattice StateG
q7g = atom Q7g
q8g :: BM.FreeLattice StateG
q8g = atom Q8g
q9g :: BM.FreeLattice StateG
q9g = atom Q9g
q10g :: BM.FreeLattice StateG
q10g = atom Q10g

tg :: StateG -> Map.Map (IOAct IG OG) (BM.FreeLattice ((), StateG))
tg = nonDetConcTransFromMRel
    [(Q0g, on, q1g /\ q3g /\ q5g /\ q8g)
    ,(Q1g, ag, q2g)
    ,(Q2g, c,  top)
    ,(Q3g, bg, q4g)
    ,(Q4g, t,  top)
    ,(Q4g, tm, top)
    ,(Q5g, bg, q6g \/ q7g)
    ,(Q6g, cm, top)
    ,(Q7g, tm, top)
    ,(Q8g, ag, q9g)
    ,(Q8g, bg, q9g)
    ,(Q9g, c,  q10g)
    ,(Q9g, t,  q10g)
    ,(Q9g, cm, q10g)
    ,(Q9g, tm, q10g)
    ,(Q10g, take, q1g /\ q3g /\ q5g /\ q8g)
    ]
sg :: AutSyntax BM.FreeLattice StateG (IOAct IG OG) ()
sg = automaton q0g menug tg

testSpecG :: Test
testSpecG = TestCase $ do
    let rg = interpretConcreteFree sg
    assertEqual "sg after ?On ?B !T" bot (stateConf $ rg `after` on `after` bg `after` t)
    assertEqual "sg after ?On ?B !TM" q10g (stateConf $ rg `after` on `after` bg `after` tm)

testSpecGQuiescent :: Test
testSpecGQuiescent = TestCase $ do
    let rg = interpretQuiescentConcreteFree sg
    assertEqual "Δ(sg) after δ ?On δ ?B !T" bot (stateConf $ rg `afters` [δ, asSuspended on, δ, asSuspended bg, asSuspended t])
    assertEqual "Δ(sg) after δ ?On δ ?B δ" bot (stateConf $ rg `afters` [δ, asSuspended on, δ, asSuspended bg, δ])
    assertEqual "Δ(sg) after δ ?On δ ?B !TM" q10g (stateConf $ rg `afters` [δ, asSuspended on, δ, asSuspended bg, asSuspended tm])
    assertEqual "Δ(sg) after δ ?On δ ?B δ" bot (stateConf $ rg `afters` [δ, asSuspended on, δ, asSuspended bg, δ])

sDoubleState :: BM.FreeLattice Integer
sDoubleState = BM.disjunction [0 :: Integer, 1]
tDoubleRecursion :: Integer -> Map.Map (IOAct String String) (BM.FreeLattice ((), Integer))
tDoubleRecursion = nonDetConcTransFromMRel
    [(0, In "act", sDoubleState)
    ,(1, In "act", sDoubleState)
    ]
sDoubleRecursion :: AutSyntax BM.FreeLattice Integer (IOAct String String) ()
sDoubleRecursion = automaton sDoubleState [In "act"] tDoubleRecursion

testExponentialNonDeterminism :: Test
testExponentialNonDeterminism = TestCase $ do
    -- take 1000 steps, each 'duplicating' the state configuration. With deduplication, the state configuration should still have size 2
    let doubleRecursion = interpretConcreteFree sDoubleRecursion
        BM.FreeLattice conf = stateConf $ doubleRecursion `afters` replicate 1000 (In "act")
        nrStatesAfterBlowup = Set.size . Set.unions $ conf
    assertEqual ("only 2 states in automaton but found " ++ show nrStatesAfterBlowup ++ " in state configuration") 2 nrStatesAfterBlowup

