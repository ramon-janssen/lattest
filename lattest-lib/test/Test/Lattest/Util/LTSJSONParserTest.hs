{-# LANGUAGE QuasiQuotes #-}

module Test.Lattest.Util.LTSJSONParserTest
    ( testLTSJSONParserNominal
    , testLTSJSONParserMultipleInitial
    , testLTSJSONParserUnknownGate
    , testLTSJSONParserMissingSwitches
    , testLTSJSONParserInvalidLocationId
    ) where

import Data.List (isInfixOf)
import qualified Data.Set as Set
import qualified Text.RawString.QQ as QQ
import Test.HUnit
import Lattest.Model.Alphabet(IOAct(..))
import Lattest.Model.Automaton(alphabet, prettyPrint)
import Lattest.Util.LTSJSONParser(ltsFromJSONFile)

testDir :: FilePath
testDir = "./test/Test/Lattest/Util/LTSJSONExamples/"

-- | Check that the error string contains the expected substring.
assertErrorContains :: String -> String -> Either String a -> Assertion
assertErrorContains label errsubstr (Right _)  =
    assertFailure (label ++ ": expected an error containing '" ++ errsubstr ++ "', but parsing succeeded")
assertErrorContains label errsubstr (Left err) =
    assertBool
        (label ++ ": expected error to contain '" ++ errsubstr ++ "', got: " ++ err)
        (errsubstr `isInfixOf` err)

{-|
Evaluate nominal case with:
- integer location ids and a single initial location
- gates with and without shortnames
- multiple switches from the same location with the same gate (combined with ∧)
- completion of unspecified inputs (⊤) and outputs (⊥)
-}
testLTSJSONParserNominal :: Test
testLTSJSONParserNominal = TestCase $ do
    result <- ltsFromJSONFile (testDir ++ "nominal_int_locations.json")
    case result of
        Left err -> assertFailure ("expected successful parse, got: " ++ err)
        Right (ltsId, lts) -> do
            assertEqual "LTS id" "LTS1" ltsId
            assertEqual "alphabet"
                (Set.fromList [In "coin", In "I2", Out "coffee", Out "tea"])
                (alphabet lts)
            assertBool failureMessage (expected == actual)
                where
                actual   = "\n" ++ prettyPrint lts ++ "\n"
                failureMessage = "print of LTS does not match, expected:" ++ expected ++ "but received:" ++ actual
                expected = [QQ.r|
initial location configuration: "0"
locations: "0", "1", "2"
transitions:
"0"  ――?"I2"⟶  ⊤
"0"  ――?"coin"⟶  ((),"1") ∧ ((),"2")
"0"  ――!"coffee"⟶  ⊥
"0"  ――!"tea"⟶  ⊥
"1"  ――?"I2"⟶  ⊤
"1"  ――?"coin"⟶  ⊤
"1"  ――!"coffee"⟶  ((),"0")
"1"  ――!"tea"⟶  ⊥
"2"  ――?"I2"⟶  ⊤
"2"  ――?"coin"⟶  ⊤
"2"  ――!"coffee"⟶  ⊥
"2"  ――!"tea"⟶  ((),"0")
|]

{-|
Evaluate nominal case with:
- no id (defaults to "")
- string location ids and a list of initial locations
- numeric gate ids
-}
testLTSJSONParserMultipleInitial :: Test
testLTSJSONParserMultipleInitial = TestCase $ do
    result <- ltsFromJSONFile (testDir ++ "nominal_multiple_initial.json")
    case result of
        Left err -> assertFailure ("expected successful parse, got: " ++ err)
        Right (ltsId, lts) -> do
            assertEqual "LTS id" "" ltsId  -- no ID defined
            assertEqual "alphabet"
                (Set.fromList [In "press", Out "2"])
                (alphabet lts)
            assertBool failureMessage (expected == actual)
                where
                actual   = "\n" ++ prettyPrint lts ++ "\n"
                failureMessage = "print of LTS does not match, expected:" ++ expected ++ "but received:" ++ actual
                expected = [QQ.r|
initial location configuration: "a" ∧ "b"
locations: "a", "b"
transitions:
"a"  ――?"press"⟶  ((),"b")
"a"  ――!"2"⟶  ⊥
"b"  ――?"press"⟶  ⊤
"b"  ――!"2"⟶  ((),"a")
|]

----- Non-nominal cases -----

-- | Switch refers to an undefined gate.
testLTSJSONParserUnknownGate :: Test
testLTSJSONParserUnknownGate = TestCase $ do
    result <- ltsFromJSONFile (testDir ++ "unknown_gate.json")
    assertErrorContains "Test unknown gate" "unknown gate 'I3' in switch 's2'" result

-- | The mandatory "switches" field is absent from the JSON.
testLTSJSONParserMissingSwitches :: Test
testLTSJSONParserMissingSwitches = TestCase $ do
    result <- ltsFromJSONFile (testDir ++ "missing_switches.json")
    assertErrorContains "Test missing switches" "switches" result
    assertErrorContains "Test missing switches" "not found" result

-- | A location id is neither a string nor a number.
testLTSJSONParserInvalidLocationId :: Test
testLTSJSONParserInvalidLocationId = TestCase $ do
    result <- ltsFromJSONFile (testDir ++ "invalid_location_id.json")
    assertErrorContains "Test invalid location id" "expected string or number for LocationId" result
