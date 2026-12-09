{-# LANGUAGE GADTs #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE TupleSections #-}
{-# LANGUAGE ViewPatterns #-}

module Lattest.Util.LTSJSONWriter (
  ltsToJSONFile,
  ltsListToJSONFile,
) where

import Data.Aeson (object, (.=))
import Lattest.Model.Alphabet (IOAct (..), isOutput, isInput, maybeFromInput, maybeFromOutput, isInputInteract, isOutputInteract)
import Lattest.Model.Automaton (AutSyntax (..))
import Lattest.Model.BoundedMonad
import Lattest.Model.StandardAutomata (allLocations)
import qualified Data.Aeson as JSON
import qualified Data.ByteString.Lazy as BSL
import qualified Data.Map as Map
import qualified Data.Set as Set
import Data.Maybe (mapMaybe)

-- | Assign every location a string id, TODO find a nice way to flatten them
-- currently just showing, not sure what's wrong with that?
assignLocationIds :: (Show loc) => Set.Set loc -> Map.Map loc String
assignLocationIds = Map.fromSet show

-- | The initial location(s): single id for atomic, or an array of ids when the initial
-- location is a conjunction.
initLocationJSON :: Ord loc => Map.Map loc String -> FreeLattice loc -> JSON.Value
initLocationJSON locIds locs'
  | Left err   <- asConjunction locs' = error $ "iniLocationJSON error: " <> err
  | Right locs <- asConjunction locs' = JSON.toJSON $ map (locIds Map.!) $ Set.toList locs

-- | Given ID, LTS, the names of guards and assignments, the enums, the names of the fields of the structures (as given by
-- the parser), and the initial valuation, make a JSON.
-- A part of a guard that is not in the given guard map is named after its text ('prettyExpr'), so the file can not be
-- loaded again.
ltsToJSON :: (Ord loc, Show loc) => String -> AutSyntax FreeLattice loc (IOAct String String) () -> JSON.Value
ltsToJSON sid lts =
    object
        [ "id" .= sid
        , "initial_location" .= initLocationJSON locIds (initConf lts)
        , "locations" .= Map.elems locIds
        , "switches" .= Map.fromList (zip (map show [1::Int ..]) switches')
        , "inputGates"  .= (Map.fromList . map (\x -> (x, GateDefJson x)) . mapMaybe maybeFromInput . Set.toList $ alphabet lts)
        , "outputGates" .= (Map.fromList . map (\x -> (x, GateDefJson x)) . mapMaybe maybeFromOutput . Set.toList $ alphabet lts)
        ]
    where
    locs = allLocations lts
    locIds = assignLocationIds locs

    switches = Set.toList $ Set.unions $ Set.map (\l -> Set.fromList $ map (l,) $ Map.toList $ transRel lts l) locs
    switches' = map
                  (\(l,(act, ml)) -> Switch
                    (locIds Map.! l)
                    (case act of
                      In x -> x
                      Out x -> x)
                    (((locIds Map.!) . snd) <#> ml))
                  $ filter
                    (not . (\(act, gal) -> (isForbidden gal && isOutput act) || (isUnderspecified gal && isInput act)) . snd)
                    switches


newtype GateDefJson = GateDefJson
    { gateDefJsonShortname :: String
    }
instance JSON.ToJSON GateDefJson where
  toJSON (GateDefJson shortname) = object ["shortname" .= shortname]

data Switch = Switch String String (FreeLattice String) deriving Show
instance JSON.ToJSON Switch where
  toJSON s@(Switch loc act dloc)
   | Left err <- asConjunction dloc = error $ "Error in serializing a switch: " <> err <> show s
   | Right (Set.toList -> [endloc]) <- asConjunction dloc = object
      [ "init_loc" .= loc
      , "gate" .= act
      , "end_loc" .= endloc
      ]
   | Right (Set.toList -> gals) <- asConjunction dloc = JSON.toJSON $ map (Switch loc act . atom) gals

-- | Write a single LTS to a JSON file.
ltsToJSONFile :: (Ord loc, Show loc)
              => FilePath
              -> String
              -> AutSyntax FreeLattice loc (IOAct String String) ()
              -> IO ()
ltsToJSONFile path sid lts = BSL.writeFile path (JSON.encode (ltsToJSON sid lts))

-- | Write a list of LTSs to a single file containing a JSON array.
ltsListToJSONFile :: (Ord loc, Show loc)
                  => FilePath
                  -> [(String, AutSyntax FreeLattice loc (IOAct String String) ())]
                  -> IO ()
ltsListToJSONFile path ltss = BSL.writeFile path (JSON.encode [ ltsToJSON sid lts | (sid, lts) <- ltss ])

