{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Lattest.Util.LTSJSONParser (
    ltsFromJSONFile,
    ltsListFromJSONFile,
) where

import Control.Monad (forM)
import Data.Foldable (toList)
import qualified Data.Aeson as JSON
import qualified Data.ByteString.Lazy as BSL
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (unpack)
import Data.Maybe (fromMaybe)
import Lattest.Model.Alphabet (IOAct (..))
import Lattest.Model.Automaton (AutSyntax)
import Lattest.Model.BoundedMonad (FreeLattice, atom, (/\), meets)
import Lattest.Model.StandardAutomata (automaton)
import Data.SBV (AlgReal)
import Control.Applicative (Alternative(..))

-- Location IDs can be integers or strings in JSON; both are mapped to String for consistency.
newtype LocationId = LocationId { locId :: String }

instance JSON.FromJSON LocationId where
    parseJSON v = case v of
        JSON.String s -> pure $ LocationId (unpack s)
        JSON.Number n -> pure $ LocationId (show (round n :: Integer))
        _             -> fail $ "expected string or number for LocationId, got: " ++ show v

newtype GateId = GateId { unGateId :: String }

-- Gate IDs can be integers or strings in JSON; both are mapped to String for consistency.
instance JSON.FromJSON GateId where
    parseJSON v = case v of
        JSON.String s -> pure $ GateId (unpack s)
        JSON.Number n -> pure $ GateId (show (round n :: Integer))
        _             -> fail $ "expected string or number for GateId, got: " ++ show v

newtype GateDefJson = GateDefJson
    { gateDefJsonShortname :: Maybe String
    }

instance JSON.FromJSON GateDefJson where
    parseJSON = JSON.withObject "GateDefJson" $ \o ->
        GateDefJson <$> o JSON..:? "shortname"

data SwitchDefJson = SwitchDefJson
    { switchJsonInitLoc     :: LocationId
    , switchJsonGate        :: GateId
    , switchJsonGuard       :: Maybe [String]  -- names of guards to be conjoined
    , switchJsonAssignments :: [String]
    , switchJsonEndLoc      :: LocationId
    }

-- A "guard" field may be a single guard name, or an array of guard names (merged with &&).
instance JSON.FromJSON SwitchDefJson where
    parseJSON = JSON.withObject "SwitchDefJson" $ \o ->
        SwitchDefJson
            <$> o JSON..:  "init_loc"
            <*> o JSON..:  "gate"
            <*> (o JSON..:? "guard" >>= traverse parseGuardNames)
            <*> (o JSON..:? "assignments" JSON..!= [])
            <*> o JSON..:  "end_loc"
      where
        parseGuardNames (JSON.String s) = pure [unpack s]
        parseGuardNames (JSON.Array a)  = mapM parseGuardName (toList a)
        parseGuardNames _               = fail "guard must be a string or an array of strings"
        parseGuardName (JSON.String s) = pure (unpack s)
        parseGuardName _               = fail "guard array elements must be strings"

data LTSJsonFormat = LTSJsonFormat
    { ltsJsonId            :: String
    , ltsJsonInitLoc       :: [LocationId]
    , ltsJsonLocations     :: [LocationId]
    , ltsJsonInputGates    :: Map.Map String GateDefJson
    , ltsJsonOutputGates   :: Map.Map String GateDefJson
    , ltsJsonSwitches      :: Map.Map String SwitchDefJson
    }

instance JSON.FromJSON LTSJsonFormat where
    parseJSON = JSON.withObject "LTSJsonFormat" $ \o ->
        LTSJsonFormat
            <$> (o JSON..:? "id" JSON..!= "")
            <*> ((pure <$> o JSON..:  "initial_location") <|> o JSON..: "initial_location")
            <*> o JSON..:  "locations"
            <*> o JSON..:  "inputGates"
            <*> o JSON..:  "outputGates"
            <*> o JSON..:  "switches"
buildGateMap
    :: (String -> IOAct String String)
    -> Map.Map String GateDefJson
    -> Either String (Map.Map String (IOAct String String))
buildGateMap mkGate defs = Map.fromList <$> forM (Map.toList defs) (\(name, def) -> do
    let gateName = fromMaybe name (gateDefJsonShortname def)
    return (name, mkGate gateName ))

buildSwitchList
    :: Map.Map String (IOAct String String)
    -> Map.Map String SwitchDefJson
    -> Either String [(String, IOAct String String, String)]
buildSwitchList gateMap switchDefs =
    forM (Map.toList switchDefs) $ \(name, def) -> do
        gate <- case Map.lookup (unGateId (switchJsonGate def)) gateMap of
            Just a  -> Right a
            Nothing -> Left $ "unknown gate '" ++ unGateId (switchJsonGate def) ++ "' in switch '" ++ name ++ "'. Known gates: " <> show (Map.keys gateMap)
        let initLoc = locId (switchJsonInitLoc def)
            endLoc  = locId (switchJsonEndLoc  def)
        return (initLoc, gate, endLoc)

-- NOTE: transitions from the same location with matching gates are combined with /\
buildTransitionRel
    :: [(String, IOAct String String, String)]
    -> String
    -> Map.Map (IOAct String String) (FreeLattice ((), String))
buildTransitionRel switchList loc =
    Map.fromListWith (/\)
        [ (gate, atom ((), endLoc))
        | (initLoc, gate, endLoc) <- switchList
        , initLoc == loc
        ]

type LTSParseResult = (String, AutSyntax FreeLattice String (IOAct String String) ())

convertLTSJson :: LTSJsonFormat -> Either String LTSParseResult
convertLTSJson json = do
    inputGateMap  <- buildGateMap In  (ltsJsonInputGates json)
    outputGateMap <- buildGateMap Out (ltsJsonOutputGates json)
    let gateMap = inputGateMap `Map.union` outputGateMap
        alphabet  = Set.fromList (Map.elems gateMap)
    switchList <- buildSwitchList gateMap (ltsJsonSwitches json)
    let transRel = buildTransitionRel switchList
        initCfg  = meets $ map (atom . locId) (ltsJsonInitLoc json)
        lts      = automaton initCfg alphabet transRel
    return (ltsJsonId json, lts)

{-|
    Read a JSON file and parse an LTS from it. Returns a tuple (ID, LTS) if successful,
    or an error message if parsing fails.
-}
ltsFromJSONFile :: FilePath -> IO (Either String LTSParseResult)
ltsFromJSONFile path = do
    bytes <- BSL.readFile path
    return $ case JSON.eitherDecode bytes of
        Left  err     -> Left $ "JSON decode error: " ++ err
        Right ltsJson -> convertLTSJson ltsJson

{-|
    Read a JSON file containing a list of LTSs, and parse each one.
-}
ltsListFromJSONFile :: FilePath -> IO (Either String [LTSParseResult])
ltsListFromJSONFile path = do
    bytes <- BSL.readFile path
    return $ case JSON.eitherDecode bytes of
        Left  err      -> Left $ "JSON decode error: " ++ err
        Right ltsJsons -> forM ltsJsons convertLTSJson

instance JSON.FromJSON AlgReal where
  -- convert from the decimal JSON number directly
  parseJSON = JSON.withScientific "real" (pure . fromRational . toRational)
