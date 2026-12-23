{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE QuantifiedConstraints #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TupleSections #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{- HLINT ignore "Redundant if" -}

{-|
    This module contains the definitions and interpretations of automata models.
-}

module Lattest.Model.Automaton (
-- * Syntactical Automaton Model
-- ** Definition
AutSyntax,
initConf,
alphabet,
trans,
transRel,
-- ** Constructing Syntactical Automata
automaton,
automaton',
mkAutomaton,
mkAutomaton',
-- * Semantical Automaton Model
-- ** Definition
AutIntrpr(..),
-- ** Constructing Syntactical Automata
interpret,
inConfiguration,
-- ** Type Classes for Semantics
Completable,
implicitDestination,
TransitionSemantics,
TransitionMapping (..),
StateSemantics (..),
StepSemantics,
after,
afters,
After,
IOAfter,
ioAfter,
-- ** Exceptions
AutomatonException(..),
-- ** Finite Transition Labels
FiniteMenu,
specifiedMenu,
-- ** STS State data types
IntrpState(..),
Valuation(..),
STStdest(STSLoc),
stsTLoc,
buildGateValuation,
evalBool,
-- * Auxiliary Automaton Functions
reachable,
reachableFrom,
prettyPrint,
prettyPrintFrom,
prettyPrintIntrp,
sanityCheckLTS,
sanityCheckSTS,
Intrpr(..), PropagatesShowAndOrd,
IsSTS, IsLTS, AllOrd
)
where

import Prelude hiding (lookup)

import Lattest.Model.BoundedMonad(BoundedMonad, BoundedConfiguration, BooleanConfiguration, isForbidden, forbidden, underspecified, isSpecified, (#>>), BoundedTraversable, asDualExpr, asExpr)
import qualified Lattest.Model.BoundedMonad as BM
import Lattest.Model.Alphabet(IOAct(In,Out),isOutput,IOSuspAct,Suspended(Quiescence),IFAct,InputAttempt(..),fromSuspended,asSuspended,fromInputAttempt,asInputAttempt,SuspendedIF,asSuspendedInputAttempt,fromSuspendedInputAttempt,
    SymInteract(..),IOSymInteract,GateValue(..), IOGateValue, IOSuspGateValue, IFGateValue, SuspendedIFGateValue, SymGuard, isOutputInteract, interactionGate, isInputInteract, isInput)
import Lattest.Model.Symbolic.SolveSymPrim(substituteInGuard, evaluateGuard, isGuardSatisfiable)
import Lattest.Util.Utils((&&&), takeArbitrary)

import Control.Exception(throw,Exception)


import qualified Data.Foldable as Foldable
import Data.Functor.Identity(Identity(Identity), runIdentity)
import qualified Data.List as List
import Data.Map (Map)
import qualified Data.Map as Map
import Data.Set (Set)
import qualified Data.Set as Set

import GHC.Stack(CallStack,callStack, HasCallStack)
import Lattest.Model.Symbolic.Expr(Valuation(..), VarModel, Variable(..),Expr(..), eval, constType, varType, substConst, assignedExpr, Constant(..), assignValues, constType, withExprConstraints)
import Data.Some (Some (..))
import Data.EqP (EqP(..))
import qualified Data.Dependent.Map as DMap
import Lattest.Model.Symbolic.Internal.ExprDefs (fromConst, isLocationVar)
import Lattest.Model.Symbolic.Internal.ExprImpls (insertIntoValuation')

import Data.Kind (Type)
import Data.Type.Equality ((:~:)(..))
import Data.GADT.Compare (GEq(..))
import Control.Monad.Extra (anyM)
import Data.Bifunctor (Bifunctor(..))

type AllOrd loc i o = (Ord loc, Ord i, Ord o)

-- | Any of the STS versions
type IsSTS it loc i o i' o' = (Intrpr it, Tdest it ~ STStdest, T it i o ~ IOSymInteract i o, Q it loc ~ IntrpState loc, Act it i o ~ IOGateValue i' o', AllOrd loc i o)

-- | Any of the LTS versions
type IsLTS it loc i o = (Intrpr it, Tdest it ~ (), T it i o ~ IOAct i o, Q it loc ~ loc, Ord loc)

------------
-- syntax --
------------

{- |
    Syntactical automaton model, with locations and transitions. This is analogous to an automaton drawn on paper
    with points and arrows. Transitions are mapped to /state configurations/, see "Lattest.Model.BoundedMonad".
    Furthermore, transitions contain transition labels, both on the 'outside' and in the 'inside' of the state configuration.

    These labels are abstract and may be interpreted in various ways, e.g. a simple automaton model may directly have
    observable actions as labels, whereas a more complex automaton model may have symbolic data variables with guards,
    assignments, clocks for timing, etc.
-}
data AutSyntax m loc t tdest = Automaton {
    initConf :: m loc,
    alphabet :: Set t,
    transRel :: loc -> Map t (m (tdest, loc))
    }

-- | Construct an automaton from an initial state configuration and a transition mapping
automaton :: (BoundedConfiguration m, Completable t, Ord t, Foldable fld) => m loc -> fld t -> (loc -> Map t (m (tdest, loc))) -> AutSyntax m loc t tdest
automaton mqi alphFld transRel' = Automaton mqi alph trans'
    where -- FIXME t is now Completable, in other functions we expect actions instead of transitions to be Completable.
          -- some alternatives: instead of forbidden, just throw an error (not nice), or add a separate class for transitions
    alph = Set.fromList $ Foldable.toList alphFld
    trans' q = Map.restrictKeys (transRel' q) alph `Map.union` setToList alph implicitDestination -- left-biased union
    setToList s f = Set.foldr (\k -> Map.insert k (f k)) Map.empty s

-- | Construct an automaton from an initial state and a transition mapping
automaton' :: (BoundedMonad m, Completable t, Ord t) => loc -> Set t -> (loc -> Map t (m (tdest, loc))) -> AutSyntax m loc t tdest
automaton' = automaton . BM.ordReturn

-- | Construct an automaton from an initial state configuration and a transition mapping. This version infers the alphabet based on syntactically reachable transitions.
mkAutomaton :: forall m loc t tdest. (BoundedConfiguration m, Completable t, Ord t, Foldable m, Ord loc) => m loc -> (loc -> Map t (m (tdest, loc))) -> AutSyntax m loc t tdest
mkAutomaton mqi transRel' = automaton mqi alph transRel'
  where
    alph = getAlph mempty (Set.fromList $ Foldable.toList mqi)
    getAlph :: Set.Set loc -> Set.Set loc -> Set.Set t
    getAlph seen frontier = let
      newSeen = seen `Set.union` frontier
      transitions = frontier #>> (Set.fromList . Map.keys . transRel')
      locations = frontier #>> (Set.unions . Set.fromList . map (Set.fromList . map snd . Foldable.toList) . Map.elems . transRel')
      newFrontier = locations `Set.difference` newSeen
      in transitions `Set.union` getAlph newSeen newFrontier

-- | Construct an automaton from an initial state and a transition mapping. This version infers the alphabet based on syntactically reachable transitions.
mkAutomaton' :: (BoundedMonad m, Completable t, Ord t, Foldable m, Ord loc) => loc -> (loc -> Map t (m (tdest, loc))) -> AutSyntax m loc t tdest
mkAutomaton' = mkAutomaton . BM.ordReturn

{- |
    The transition relation as a function. Note that this function is partial, and only defined for transition labels in the alphabet of the
    automaton.
-}
trans :: Ord t => AutSyntax m loc t tdest -> loc -> t -> m (tdest, loc)
trans aut loc t = case Map.lookup t (transRel aut loc) of
    Just x -> x
    Nothing -> error "transition function only defined for transition labels in the automaton alphabet"


class (forall a. Show a => Show (m a), forall a. Ord a => Ord (m a)) => PropagatesShowAndOrd m
instance PropagatesShowAndOrd BM.Det
instance PropagatesShowAndOrd BM.FreeLattice
class (BooleanConfiguration (M intrprtype), BoundedMonad (M intrprtype), Foldable (M intrprtype)
      , PropagatesShowAndOrd (M intrprtype)
      -- can't do this for Q, because `Q intrprtype` is not a type constructor but a partially applied type synonym
      -- also the below doesn't work: it typechecks, but doesn't resolve like I want it to.
      -- , forall q loc. (q ~ Q intrprtype loc, Show loc) => Show q, forall q loc. (q ~ Q intrprtype loc, Ord loc) => Ord q
      -- , forall m a. (m ~ M intrprtype, Show a) => Show (m a), forall m a. (m ~ M intrprtype, Ord a) => Ord (m a))
      )
      => Intrpr intrprtype where
  -- | The atomic state of the interpreter: generally either 'loc' (for LTSs) or 'IntrpState loc' (for STSs).
  type family Q intrprtype loc
  -- | The transitions of the automaton: generally either 'IOAct i o' (for LTSs) or 'IOSymInteract i o' (for STSs).
  type family T intrprtype i o
  -- | Transition destination: generally either '()' (for LTSs) or 'STStdest' (for STSs).
  type family Tdest intrprtype
  {- | Action type: similar to the transitions, but for STSs this contains constants instead of variables,
       and this is also where quiescence and input-failure are represented.
  -}
  type family Act intrprtype i o
  -- | The (non-)determinism of the automaton. Lattest provides `Det` and `FreeLattice`, but other types are possible.
  type family M intrprtype :: Type -> Type


---------------
-- interpret --
---------------

{- |
    Semantical automaton model. This model contains a reference to the syntactical automaton on which it is based,
    but it also contains a state configuration with semantical states.

    The difference between the locations from the syntactical model and the states from the semantical model depends
    on the automaton interpret. E.g. for a simple automaton model, states and locations may be the same, whereas a more
    complex automaton model may have states consisting of syntactical locations combined with valuations for data
    variables, clocks for timing, etc.
-}
data AutIntrpr it loc i o = AutInterpretation {
    stateConf :: M it (Q it loc),
    syntacticAutomaton :: AutSyntax (M it) loc (T it i o) (Tdest it)
    }

{- |
    Infer a semantical model from a syntactical model, based on the appropriate instance of the 'AutomatonSemantics' typeclass.
    Note that an automaton may be interpreted in multiple ways, so the type checker may need a hint on which semantical
    automaton is requested. This can be avoided by calling more specific, pre-typed variants of 'interpret' in
    "Lattest.Adapter.StandardAdapters".
-}
interpret :: (StepSemantics it loc i o tdest) => AutSyntax (M it) loc (T it i o) (Tdest it) -> (loc -> Q it loc) -> AutIntrpr it loc i o
interpret aut initState = AutInterpretation { stateConf = initState BM.<#> initConf aut, syntacticAutomaton = aut }

-- | The given model, in the given configuration.
inConfiguration :: AutIntrpr it loc i o -> M it (Q it loc) -> AutIntrpr it loc i o
inConfiguration aut conf = aut {stateConf = conf}

-- | The Completable typeclass defines which types can be used as labels on transitions.
class Completable act where
    {- |
        Defines the implicit state configuration reached by a given transition label if that label is omitted from 
        a syntactical automaton. E.g. if a state contains no outgoing transition for an output label, that label
        is often considered to map to the 'forbidden' state configuration.
    -}
    implicitDestination :: BoundedConfiguration m => act -> m any

class TransitionMapping t act where
    {- |
        Map an action to a matching transition. E.g. a concrete value on some channel that matches with the symbolic representation of that channel.
        'Nothing' indicates an action that occurs within a location, without explicit transition.
    -}
    asTransition :: Set t -> act -> Maybe t

{- |
    TransitionSemantics expresses that the interpret of a syntactic transition can be expressed in terms of actions. E.g. symbolic transitions with
    interaction variables that can be expressed in terms of concrete observed values.
-}
class (Ord (T it i o), Completable act, TransitionMapping (T it i o) act, StateSemantics loc (Q it loc), act ~ Act it i o) => TransitionSemantics it loc i o act where
    {- |
        Find the syntactic transition that applies for the given semantic action value, or alternatively a move within the location.
        The function may be partial, following the given alphabet.
    -}
    takeTransition :: (BoundedMonad (M it)) => Q it loc -> Set (T it i o) -> act -> (T it i o -> M it (Tdest it, loc)) -> Move (M it) (T it i o) (Tdest it) loc
    takeTransition q alph act trans' = case asTransition alph act of
        Nothing -> LocationMove $ BM.ordReturn $ asLoc q
        Just t -> TransitionMove (t, trans' t)

class (Ord (T it i o), Completable act, TransitionMapping (T it i o) act, StateSemantics loc (Q it loc), act ~ Act it i o) => IOTransitionSemantics it loc i o act where
    {- |
        Find the syntactic transition that applies for the given semantic action value, or alternatively a move within the location.
        The function may be partial, following the given alphabet.
    -}
    ioTakeTransition :: (BoundedTraversable (M it), BooleanConfiguration (M it)) => Q it loc -> Set (T it i o) -> act -> (T it i o -> (M it) (Tdest it, loc)) -> IO (Move (M it) (T it i o) (Tdest it) loc)
    ioTakeTransition q alph act trans' = return $ case asTransition alph act of
        Nothing -> LocationMove $ BM.ordReturn (asLoc q)
        Just t -> TransitionMove (t, trans' t)

{- |
    Data structure needed to express that an automaton may transition from one location to another, but it may also 'transition'
    within a single state, e.g. the passing of time in a timed automaton.
-}
data Move m t tdest loc = TransitionMove (t, m (tdest, loc)) | LocationMove (m loc)

{- |
    StateSemantics expresses that the interpret of a syntactic location can be expressed in terms of state q. E.g. a location symbolic variables can be 
    given in terms of valuations of these variables.
-}
class (Ord q) => StateSemantics loc q where
    -- | from a state, extract the corresponding location
    asLoc :: q -> loc

{- |
    StepSemantics expresses that we can move through an automaton run with state semantics by applying the transition semantics
    The transition consists of two parts: one global part outside the configuration monad (e.g. describing the action that applies to that transition),
    described by the transition semantics, and a local part inside the monad, bound to the destination state (e.g. to update symbolic variables for a state).
-}
class (StateSemantics loc (Q it loc), BoundedMonad (M it), tdest ~ Tdest it) => StepSemantics it loc i o tdest where -- we need the tdest typearg to avoid overlapping instances
    {- |
        Given the current state, an action and the transition matching that action, and a new location and local transition, produce the new state
        The case of no transition (i.e. no transition applies in the TransitionSemantics) can be used to move within a location.
    -}
    move :: Q it loc -> Act it i o -> Maybe (T it i o, Tdest it) -> loc -> M it (Q it loc)

type After it loc i o = (Intrpr it, StepSemantics it loc i o (Tdest it), TransitionSemantics it loc i o (Act it i o), Ord (T it i o))

{- |
    Take a step for the given action, according to the step semantics to move from one state configuration to another. May throw an AutomatonException.
-}
after :: forall it loc i o. (After it loc i o)
      => AutIntrpr it loc i o -> Act it i o -> AutIntrpr it loc i o
after aut act = runIdentity $ afterInternal takeTransitionId fmapId aut act
    where
    takeTransitionId :: Q it loc -> Set (T it i o) -> Act it i o -> (T it i o -> M it (Tdest it, loc)) -> Identity (Move (M it) (T it i o) (Tdest it) loc)
    takeTransitionId q alph act' trans' = Identity $ takeTransition @it @_ @i @o q alph act' trans'
    fmapId :: (BM.OrdFunctor f, Ord y) => (x -> Identity y) -> f x -> Identity (f y)
    fmapId f = Identity . BM.ordMap (runIdentity . f)

-- note: this class needs 'tdest' as an argument to prevent the two instances below from counting as duplicates
class (tdest ~ Tdest it) => IOAfter it loc i o tdest where
    ioAfter :: AutIntrpr it loc i o -> Act it i o -> IO (AutIntrpr it loc i o)

instance (After it loc i o, Tdest it ~ ()) => IOAfter it loc i o () where
    ioAfter aut act = return $ after aut act

instance (StepSemantics it loc i o tdest, IOTransitionSemantics it loc i o (Act it i o), BooleanConfiguration (M it), Ord (T it i o), BM.OrdTraversable (M it), Tdest it ~ STStdest, Intrpr it)
      => IOAfter it loc i o STStdest where
    ioAfter = afterInternal (ioTakeTransition @it @_ @i @o) BM.ordTraverse

afterInternal
  :: forall it loc i o execM tdest
   . (Intrpr it, StepSemantics it loc i o tdest, Monad execM, Ord (T it i o))
  => (Q it loc -> Set (T it i o) -> Act it i o -> (T it i o -> (M it) (Tdest it, loc)) -> execM (Move (M it) (T it i o) (Tdest it) loc))
  -> ((Q it loc -> execM ((M it) (Q it loc))) -> (M it) (Q it loc) -> execM ((M it) ((M it) (Q it loc))))
  -> AutIntrpr it loc i o
  -> Act it i o
  -> execM (AutIntrpr it loc i o)
afterInternal internalTakeTransition fmapmq intrpr act' = do
    let aut = syntacticAutomaton intrpr
        toNewStateConfig = afterInternal' @it @loc @i @o internalTakeTransition (alphabet aut) (transRel aut) act'
    stateConf' <- toNewStateConfig `fmapmq` stateConf intrpr
    return $ intrpr { stateConf = BM.ordJoin stateConf' }

afterInternal'
  :: forall it loc i o execM tdest
   . (HasCallStack, Intrpr it, StepSemantics it loc i o tdest, Ord (T it i o), Monad execM)
  => (Q it loc -> Set (T it i o) -> Act it i o -> (T it i o -> M it (Tdest it, loc)) -> execM (Move (M it) (T it i o) (Tdest it) loc))
  -> Set (T it i o)
  -> (loc -> Map (T it i o) (M it (Tdest it, loc)))
  -> Act it i o
  -> Q it loc
  -> execM (M it (Q it loc))
afterInternal' internalTakeTransition alph transMap act q = do
    t <- internalTakeTransition q alph act (lookupAction $ transMap $ asLoc q)
    return $ BM.ordJoin $ case t of
        LocationMove mloc -> move @it @loc @i @o q act Nothing BM.<#> mloc
        TransitionMove (t', mtdestloc) -> moveAlongTransition q act t' BM.<#> mtdestloc
            where
            moveAlongTransition q' act' t'' (tdest, loc) = move @it @loc @i @o q' act' (Just (t'', tdest)) loc
        where
        lookupAction :: (Ord k) => Map k a -> k -> a
        lookupAction m k = case Map.lookup k m of
            Just v -> v
            Nothing -> throw $ ActionOutsideAlphabet callStack
{-
after' :: (HasCallStack, StepSemantics it loc i o tdest) => Set t -> (loc -> Map t (m (tdest, loc))) -> act -> q -> m q
after' alph transMap act q = BM.ordJoin $ case takeTransition (asLoc q) alph act (lookupAction $ transMap $ asLoc q) of
    LocationMove mloc -> move q act (nothingTTdest transMap) BM.<#> mloc
        where
         -- ugly solution to get a Nothing of the type (Maybe (t, tdest)) without ScopedTypeVariables
        nothingTTdest :: (x1 -> Map t (x2 (tdest, x3))) -> Maybe (t, tdest)
        nothingTTdest _ = Nothing
    TransitionMove (t, mloc) -> moveAlongTransition q act t BM.<#> mloc
        where
        moveAlongTransition q act t (tdest, loc) = move q act (Just (t, tdest)) loc
    where
    lookupAction :: Ord k => Map k a -> k -> a
    lookupAction m k = case Map.lookup k m of
        Just v -> v
        Nothing -> throw $ ActionOutsideAlphabet callStack
-}

-- | Take a sequence of transitions for the given actions.
afters :: (StepSemantics it loc i o tdest, TransitionSemantics it loc i o (Act it i o), Ord ((M it) (Q it loc)), Show (T it i o), Show ((M it) (Tdest it, loc)), Intrpr it, Ord loc)
       => AutIntrpr it loc i o -> [Act it i o] -> AutIntrpr it loc i o
afters aut [] = aut
afters aut (act:acts) = aut `after` act `afters` acts

-- | Exceptions that can occur when working with automata.
newtype AutomatonException
    -- | Thrown during a computation of `after` for an action outside the automaton alphabet.
    = ActionOutsideAlphabet CallStack
    deriving (Show)
instance Eq AutomatonException where
    (==) (ActionOutsideAlphabet _) (ActionOutsideAlphabet _) = True
instance Ord AutomatonException where
    (<=) (ActionOutsideAlphabet _) (ActionOutsideAlphabet _) = True

instance Exception AutomatonException

------------------------------------------------------------------
-- utility function to obtain the menu of outgoing transitions --
------------------------------------------------------------------
-- note: this only shows the transitions that are syntactically present in the automaton, so e.g. not quiescence, including underspecified/forbidden transitions
transMenu :: (Foldable m, BM.OrdFunctor m, Ord t) => AutSyntax m mloc t tdest -> Set t
transMenu aut = let
    stateToMenu = Set.fromList . Map.keys . transRel aut
    in Set.unions $ stateToMenu BM.<#> initConf aut

{-|
    The class of automata with a finite list of concrete actions matching to outgoing transitions for every state.
    This property is useful for e.g. test selection.
-}
class TransitionMapping t act => FiniteMenu t act where
    -- menu of actions that are semantically present in the automaton, including underspecified/forbidden transitions
    asActions :: t -> [act]
    locationActions :: AutSyntax m mloc t tdest -> [act]

actionMenu :: (Foldable m, Ord t, Ord act, FiniteMenu t act, BoundedMonad m) => AutSyntax m mloc t tdest -> [act]
actionMenu aut = (locationActions aut ++) $ concat $ BM.ordMap asActions $ Set.toList $ transMenu aut

-- | Menu of specified actions that are semantically present in the automaton.
specifiedMenu :: (Intrpr it, StepSemantics it loc i o tdest, TransitionSemantics it loc i o (Act it i o), Ord (Act it i o), FiniteMenu (T it i o) (Act it i o))
    => AutIntrpr it loc i o -> [Act it i o]
specifiedMenu aut = [act | act <- actionMenu $ syntacticAutomaton aut, isSpecified $ stateConf $ aut `after` act]

-----------------------------------------------------------------------------------------------
-- special case where the semantic states and actions are directly represented syntactically --
-----------------------------------------------------------------------------------------------

-- note: This seems undesireable to me, both because there are no guarantees that this gets
-- overlapped when we want it to, and when using this straight-up.
-- instance {-# OVERLAPPABLE #-} (Completable act) where
--     implicitDestination _ = forbidden

instance TransitionMapping act act where
    asTransition _ = Just

instance (Ord loc, Ord act, act ~ IOAct i o, act ~ Act it i o, IsLTS it loc i o) => TransitionSemantics it loc i o (IOAct i o)

instance FiniteMenu act act where
    asActions t = [t]
    locationActions _ = error "unknown what actions are possible"

instance Ord q => StateSemantics q q where
    asLoc = id

instance (BoundedMonad (M it), IsLTS it loc i o)
        => StepSemantics it loc i o () where
    move _ _ _ = BM.ordReturn

----------------
-- quiescence --
----------------
instance (Completable (IOAct i o)) where
    implicitDestination (Out _) = forbidden
    implicitDestination _ = underspecified

instance TransitionMapping (IOAct i o) (IOSuspAct i o) where
    asTransition _ (Out Quiescence) = Nothing
    asTransition _ other = Just $ fromSuspended other

instance (Ord q, Ord i, Ord o, Act it i o ~ IOSuspAct i o, IsLTS it q i o) => TransitionSemantics it q i o (IOSuspAct i o) where
    -- TODO this takeTransition only detects plain 'forbidden', not if hidden in e.g. symbolic locations
    takeTransition loc alph (Out Quiescence) m = LocationMove $ if hasQuiescence (Map.fromSet m alph) then BM.ordReturn loc else forbidden
    takeTransition _ _ act m = TransitionMove (fromSuspended act, m $ fromSuspended act)

instance FiniteMenu (IOAct i o) (IOSuspAct i o) where
    asActions t = [asSuspended t]
    locationActions _ = [Out Quiescence]

hasQuiescence :: BoundedMonad m => Map (IOAct i o) (m (tdest, loc)) -> Bool
hasQuiescence m = not $ any (isOutput . fst &&& not . isForbidden . snd) (Map.toList m)

-------------------
-- input-failure --
-------------------

instance TransitionMapping (IOAct i o) (IFAct i o) where
    asTransition _ (In (InputAttempt(_, False))) = Nothing
    asTransition _ other = Just $ fromInputAttempt other

instance (Ord q, Ord i, Ord o, Act it i o ~ IFAct i o, IsLTS it q i o) => TransitionSemantics it q i o (IFAct i o) where
    -- TODO this takeTransition only detects plain 'forbidden', not if hidden in e.g. symbolic locations
    takeTransition _ _ (In (InputAttempt(i, False))) m =
        let mtdestloc = m $ In i
        in LocationMove $ if isSpecified mtdestloc
            then forbidden -- if ?i is specified, then the failure of ?i is forbidden
            else underspecified -- input failure is not repetitive: it is allowed, and nothing can be done afterwards, i.e., underspecified
    takeTransition _ _ act' m = TransitionMove (fromInputAttempt act', m $ fromInputAttempt act')

instance FiniteMenu (IOAct i o) (IFAct i o) where
    asActions t = [asInputAttempt t]
    locationActions _ = []

--------------------------------
-- input-failure + quiescence --
--------------------------------

instance TransitionMapping (IOAct i o) (SuspendedIF i o) where
    asTransition _ (In (InputAttempt(_, False))) = Nothing
    asTransition _ (Out Quiescence) = Nothing
    asTransition _ other = Just $ fromSuspendedInputAttempt other

instance (Ord loc, Ord i, Ord o, IsLTS it loc i o, Act it i o ~ SuspendedIF i o) => TransitionSemantics it loc i o (SuspendedIF i o) where
    -- TODO this takeTransition only detects plain 'forbidden', not if hidden in e.g. symbolic locations
    takeTransition _ _ (In (InputAttempt(i, False))) m =
        let mtdestloc = m $ In i
        in LocationMove $ if isSpecified mtdestloc
            then forbidden -- if ?i is specified, then the failure of ?i is forbidden
            else underspecified -- input failure is not repetitive: it is allowed, and nothing can be done afterwards, i.e., underspecified
    takeTransition loc alph (Out Quiescence) m = LocationMove $ if hasQuiescence (Map.fromSet m alph) then forbidden else BM.ordReturn loc
    takeTransition _ _ act m = TransitionMove (fromSuspendedInputAttempt act, m $ fromSuspendedInputAttempt act)

instance FiniteMenu (IOAct i o) (SuspendedIF i o) where
    asActions t = [asSuspendedInputAttempt t]
    locationActions _ = [Out Quiescence]

--------------------------------
-- STS interpretation --
--------------------------------

data IntrpState a = IntrpState a Valuation deriving (Eq, Ord, Functor)

instance Show a => Show (IntrpState a) where
    show (IntrpState a v) = show (a,v)

-- TODO: either turn this into a type synonym (type STStdest = (SymGuard, VarModel)) if we want the tuple,
-- or a data type (data STStdest = STSLoc SymGuard VarModel) if we want the constructor. No reason to have both.
newtype STStdest = STSLoc (SymGuard,VarModel) deriving (Eq, Ord)

stsTLoc :: SymGuard -> VarModel -> STStdest
stsTLoc g a = STSLoc (g,a)

instance Show STStdest where
    show (STSLoc (g,a)) =  show g ++ ", " ++ show a

instance Completable (IOGateValue i o) where
    implicitDestination (GateValue g _) = implicitDestination g

instance Completable (IOSymInteract i o) where
    implicitDestination (SymInteract g _ ) = implicitDestination g

instance Ord a => StateSemantics a (IntrpState a) where
    asLoc (IntrpState l _) = l

instance (Ord g, TransitionMapping g g') => TransitionMapping (SymInteract g) (GateValue g') where
  asTransition interactions (GateValue g vals) = do
    let ts = Set.map interactionGate interactions
    ig' <- asTransition ts g
    case List.find (\(SymInteract ig _) -> ig == ig') (Set.toList interactions) of
      Nothing -> errorWithoutStackTrace "gate not in STS alphabet"
      Just i@(SymInteract _ vars) ->
        if List.length vals /= List.length vars
          then errorWithoutStackTrace $
           "nr of values unequal to nr of parameters: " <> show (List.length vals) <> " values and " <> show (List.length vars) <> " variables"
          else if List.all (\(Some var, Some val) -> varType var `eqp` constType val) (zip vars vals)
                then Just i
                else errorWithoutStackTrace $
                "type of variable and value do not match. Variables: ["
                <> List.intercalate ", " (map (\(Some v) -> show v) vars)
                <> "], Values: ["
                <> List.intercalate ", " (map (\(Some (Constant v)) -> show v) vals)
                <> "]"

-- note: This purposely does not use TransitionMapping (i.e. 'g' is IOAct i o),
-- restricting it to STSs without quiescence and/or input-failure. Supporting those would typecheck, but not behave as intended
-- (it'd be similar to removing the re-implementation of takeTransition from the quiescent and/or input-failured instances for LTSs)
instance (Ord loc, Completable (GateValue g), Ord i, Ord o, IsSTS it loc i o i o, Act it i o ~ GateValue g) => TransitionSemantics it loc i o (GateValue g) where

instance (BoundedMonad (M it), IsSTS it loc i o i' o') => StepSemantics it loc i o STStdest where
  move (IntrpState _l1 stateValuation) gv@(GateValue _ gateVals) (Just (SymInteract _ gateVars, STSLoc (guard,assign))) l2 =
    let gateValuation = buildGateValuation gateVars gateVals
        -- valuation = Map.foldrWithKey (\x xval m -> insertIntoValuation x xval m) gateValuation stateValuation
        valuation = Valuation $ runValuation stateValuation `DMap.union` runValuation gateValuation
    in if not $ evalBool valuation guard
        then implicitDestination gv
        else let stateValuation2 = Valuation $ DMap.mapWithKey (\var val -> assignNewValue var val valuation assign) $ runValuation stateValuation
              in BM.ordReturn $ IntrpState l2 stateValuation2
    where
    assignNewValue :: Variable t -> Constant t -> Valuation -> VarModel -> Constant t
    assignNewValue var oldVal val' assign' = withExprConstraints var
                                            $ maybe oldVal (evalVal val') (assignedExpr var assign')
  move (IntrpState _ stateValuation) _ Nothing l2 = BM.ordReturn (IntrpState l2 stateValuation) -- TODO check if this is correct
buildGateValuation :: [Some Variable] -> [Some Constant] -> Valuation
buildGateValuation gateVars gateVals = assignValues
  $ (\(Some gateVar, Some gateVal) m
    -> insertIntoValuation'
        gateVar
        (case geq (varType gateVar) (constType gateVal) of
                                      Just Refl -> gateVal
                                      _ -> error "type mismatch")
        m)
    <$> zip gateVars gateVals

evalVal :: Valuation -> Expr t -> Constant t
evalVal valuation e = case eval $ substConst valuation e of
    Right v -> withExprConstraints e $ Constant v
    Left m -> error $ "evalVal: " ++ m
evalBool :: Valuation -> Expr Bool -> Bool
evalBool valuation = fromConst . evalVal valuation

--------------------
-- STS without quiescence or input-failure
--------------------
instance (Ord loc, Ord i, Ord o, IsSTS it loc i o i o) => IOTransitionSemantics it loc i o (IOGateValue i o) where
  ioTakeTransition q alph act m = return $ takeTransition @it q alph act m

--------------------
-- STS quiescence --
--------------------
instance (Ord loc, Ord i, Ord o, IsSTS it loc i o i (Suspended o)) => IOTransitionSemantics it loc i o (IOSuspGateValue i o) where
    -- TODO this takeTransition only detects plain 'forbidden', not if hidden in e.g. symbolic locations
    ioTakeTransition (IntrpState loc stateVal) alph (GateValue (Out Quiescence) vs) m
     | null vs = do
        qui <- hasSymbolicQuiescence stateVal (Map.fromSet m alph)
        return $ LocationMove $ if qui then BM.ordReturn loc else forbidden
     | otherwise = error $ "Quiescence transition with values encountered: " <> show vs
    ioTakeTransition q alph act m = return $ takeTransition' q alph (fromSuspended <$> act) m where
      -- this is a copy-paste from takeTransition, but with a slightly different type: because 'Act it' is IOSuspGateValue, we can't just call takeTransition with an IOGateValue.
      takeTransition' :: Q it loc -> Set (T it i o) -> IOGateValue i o -> (T it i o -> M it (Tdest it, loc)) -> Move (M it) (T it i o) (Tdest it) loc
      takeTransition' q' alph' act' trans' = case asTransition alph' act' of
          Nothing -> LocationMove $ BM.ordReturn $ asLoc q'
          Just t -> TransitionMove (t, trans' t)

hasSymbolicQuiescence :: (BoundedTraversable m, BooleanConfiguration m) => Valuation -> Map (IOSymInteract i o) (m (STStdest, loc)) -> IO Bool
hasSymbolicQuiescence stateVal m = do
    let syntacticallySpecifiedOutputs = filter (isOutputInteract . fst &&& not . isForbidden . snd) (Map.toList m)
        outputsAndCombinedGuards = second (asDualExpr . BM.ordMap (substituteInGuard stateVal . tdestlocToGuard)) <$> syntacticallySpecifiedOutputs
    not <$> anyM (\(SymInteract _ vars, guard) -> isGuardSatisfiable vars guard) outputsAndCombinedGuards
    where
    tdestlocToGuard (STSLoc (guard, _), _) = guard

-----------------------
-- STS input-failure --
-----------------------

-- Apparently, a failed input is a win for the SUT if it was not allowed, and a win for the tester if it was allowed.
-- TODO: this doesn't use IO, just the evaluator. Since the addition of existential and universal quantification,
-- we should move this (and probably also other users of eval) into IO, because not all expressions can be evaluated anymore.
instance (Ord loc, Ord i, Ord o, IsSTS it loc i o (InputAttempt i) o) => IOTransitionSemantics it loc i o (IFGateValue i o) where
  ioTakeTransition (IntrpState _ stateVal) alph (GateValue (In (InputAttempt(i, False))) gateVals) m =
    case asTransition alph (coerceIO (GateValue (In (InputAttempt (i, True))) gateVals) alph) of
      Nothing -> error "TransitionSemantics IFGateValue: error"
      Just interact'@(SymInteract _ gateVars) ->
        let gateVal = buildGateValuation gateVars gateVals
            mtdestloc = m interact'
            --TODO: check asExpr vs asDualExpr vs asBool on isSatisfiable atoms
            guard = asExpr $ tdestlocToGuard BM.<#> mtdestloc
            guardVal = evaluateGuard $ substituteInGuard gateVal $ substituteInGuard stateVal guard
        in return $ LocationMove $ if isSpecified mtdestloc && guardVal
                                    then forbidden
                                    else underspecified
    where
    tdestlocToGuard (STSLoc (guard, _), _) = guard
    coerceIO :: IFGateValue i o -> Set.Set (IOSymInteract i o) -> IFGateValue i o
    coerceIO = const
  ioTakeTransition q alph gateValue m = return $ takeTransition' q alph (fromInputAttempt <$> gateValue) m where
      -- this is a copy-paste from takeTransition, but with a slightly different type: because 'Act it' is IFGateValue, we can't just call takeTransition with an IOGateValue.
      takeTransition' :: Q it loc -> Set (T it i o) -> IOGateValue i o -> (T it i o -> M it (Tdest it, loc)) -> Move (M it) (T it i o) (Tdest it) loc
      takeTransition' q' alph' act' trans' = case asTransition alph' act' of
          Nothing -> LocationMove $ BM.ordReturn $ asLoc q'
          Just t -> TransitionMove (t, trans' t)

------------------------------------
-- STS input-failure + quiescence --
------------------------------------
instance (Ord loc, Ord i, Ord o, IsSTS it loc i o (InputAttempt i) (Suspended o)) => IOTransitionSemantics it loc i o (SuspendedIFGateValue i o) where
    ioTakeTransition (IntrpState loc stateVal) alph (GateValue (Out Quiescence) _) m = do
        qui <- hasSymbolicQuiescence stateVal (Map.fromSet m alph)
        return $ LocationMove $ if qui then BM.ordReturn loc else forbidden
    ioTakeTransition (IntrpState _ stateVal) alph (GateValue (In (InputAttempt(i, False))) gateVals) m =
        case asTransition alph (coerceIO (GateValue (In (InputAttempt (i, True))) gateVals) alph) of
            Nothing -> error "TransitionSemantics IFGateValue: error"
            Just interact'@(SymInteract _ gateVars) ->
                let gateVal = buildGateValuation gateVars gateVals
                    mtdestloc = m interact'
                    --TODO
                    guard = asExpr $ tdestlocToGuard BM.<#> mtdestloc
                    guardVal = evaluateGuard $ substituteInGuard gateVal $ substituteInGuard stateVal guard
                in return $ LocationMove $ if isSpecified mtdestloc && guardVal
                    then forbidden
                    else underspecified
        where
        tdestlocToGuard (STSLoc (guard, _), _) = guard
        coerceIO :: IFGateValue i o -> Set.Set (IOSymInteract i o) -> IFGateValue i o
        coerceIO = const
    ioTakeTransition q alph gateValue m = return $ takeTransition' q alph (fromSuspendedInputAttempt <$> gateValue) m where
      -- this is a copy-paste from takeTransition, but with a slightly different type: because 'Act it' is SuspendedIFGateValue, we can't just call takeTransition with an IOGateValue.
      takeTransition' :: Q it loc -> Set (T it i o) -> IOGateValue i o -> (T it i o -> M it (Tdest it, loc)) -> Move (M it) (T it i o) (Tdest it) loc
      takeTransition' q' alph' act' trans' = case asTransition alph' act' of
          Nothing -> LocationMove $ BM.ordReturn $ asLoc q'
          Just t -> TransitionMove (t, trans' t)

-------------------------
-- Auxiliary functions --
-------------------------

{- |
    Compute the set of locations that is syntactically reachable from the initial location configuration. See `reachableFrom`.
    Does not necessarily include the initial locations.
-}
reachable :: (Ord loc, Foldable m) => AutSyntax m loc t tdest -> Set loc
reachable aut = reachableFrom aut $ initConf aut

{- |
    Compute the set of locations that is syntactically reachable from the given locations.

    Note that this not involve any interpretation of the automaton, e.g. if a location of symbolic automaton is only reachable via a transition with
    a guard that is always `False`, then that location is still considered to be reachable, even if a symbolic interpretation of that automaton
    can never reach that location for any trace of concrete values.

    Does not include the given locations, unless they can be reached after at least one transition.
-}
reachableFrom :: (Ord loc, Foldable m, Foldable f) => AutSyntax m loc t tdest -> f loc -> Set loc
reachableFrom aut locations = reachableFrom' Set.empty $ Set.fromList $ Foldable.toList locations
    where
    reachableFrom' acc boundary = case takeArbitrary boundary of
        Nothing -> acc -- done, no more new states to explore
        Just (q, boundaryRem) -> -- explore the states reached by transitions from q
            let ts = transRel aut q
                qs = Set.fromList $ concatMap (fmap snd . Foldable.toList) $ Map.elems ts
                new = qs `Set.difference` acc
                acc' = acc `Set.union` new
                boundary' = boundaryRem `Set.union` new
            in reachableFrom' acc' boundary'

prettyPrint :: (Show (m (tdest, loc)), Show (m loc), Show loc, Show t, Ord loc, Foldable m) => AutSyntax m loc t tdest -> String
prettyPrint aut = prettyPrintFrom aut (initConf aut)

prettyPrintFrom :: (Show (m (tdest, loc)), Show (m loc), Show loc, Show t, Ord loc, Foldable m, Foldable f) => AutSyntax m loc t tdest -> f loc -> String
prettyPrintFrom aut fromLocs = "initial location configuration: " ++ printInitial ++ "\nlocations: " ++ printLocations ++ "\ntransitions:\n" ++ printTransitions
    where
    locations = Set.toList $ reachableFrom aut fromLocs `Set.union` Set.fromList (Foldable.toList (initConf aut))
    printInitial = show $ initConf aut
    printLocations = List.intercalate ", " (show <$> locations)
    printTransitions = List.intercalate "\n" (printTransitionsFrom <$> locations)
    printTransitionsFrom q = List.intercalate "\n" (printTransition q <$> Map.toList (transRel aut q))
    printTransition q (t, mt) = show q ++ "  ――" ++ show t ++ "⟶  " ++ show mt

prettyPrintIntrp :: (Show ((M it) (Tdest it, loc)), Show ((M it) loc), Show loc, Show ((M it) (Q it loc)), Show (T it i o), Ord loc, Foldable (M it)) => AutIntrpr it loc i o -> String
prettyPrintIntrp intrp = "current state configuration: " ++ printStateConf ++ "\n" ++ printAut
    where
    printStateConf = show $ stateConf intrp
    printAut = prettyPrint $ syntacticAutomaton intrp


sanityCheckLTS :: (Show loc, Show i, Show o, Show (M it (tdest, loc)), BM.BoundedConfiguration (M it), Ord loc, Foldable (M it), T it i o ~ IOAct i o, tdest ~ Tdest it)
            => AutIntrpr it loc i o -> Bool
sanityCheckLTS = sanityCheckInternal isInput
sanityCheckSTS :: (Show loc, Show i, Show o, IsSTS it loc i o i' o')
            => AutIntrpr it loc i o -> Bool
sanityCheckSTS intrpr = sanityCheckInternal isInputInteract intrpr && initialOnlyLocation
  where
    initialOnlyLocation =
      all (\(IntrpState _ (Valuation m)) ->
            all (\(Some v) -> if isLocationVar v then True else error $ "Variable " <> varName v <> " is initialized, but it is an InteractionVariable.")
                $ DMap.keys m)
          $ stateConf intrpr
sanityCheckInternal :: (Show loc, Show t, Show ((M it) (tdest, loc)), BM.BoundedConfiguration (M it), Ord loc, Foldable (M it), tdest ~ Tdest it, t ~ T it i o)
            => (t -> Bool) -> AutIntrpr it loc i o -> Bool
sanityCheckInternal isIn intrpr = noInputToForbidden && noOutputToUnderspecified
  where
    noInputToForbidden =
      let errs = concatMap (\l -> map (l,) . Map.toList . Map.filterWithKey (\act m -> isIn act && BM.isForbidden m) $ trans' l) locations
      in null errs || error
      ("Sanity check failed: found transition(s) that lead an input to Forbidden. "
      <> "This is technically allowed, but usually a bug: it'd make more sense to "
      <> "turn every output that leads to this location lead to Forbidden instead, "
      <> "if this behaviour is intentional. This concerns these transitions: " <> show errs
      <> " To bypass this check; use runLTSTester or runSTSTester instead of runTester.")
    noOutputToUnderspecified =
      let errs = concatMap (\l -> map (l,) . Map.toList . Map.filterWithKey (\act m -> isOut act && BM.isUnderspecified m) $ trans' l) locations
      in null errs || error
      ("Sanity check failed: found transition(s) that lead an output to Underspecified. "
      <> "This is technically allowed, but usually a bug. This concerns these transitions: " <> show errs
      <> " To bypass this check; use runLTSTester or runSTSTester instead of runTester.")
    syn = syntacticAutomaton intrpr
    trans' = transRel syn
    isOut = not . isIn
    locations = Set.toList $ reachable syn `Set.union` Set.fromList (Foldable.toList (initConf syn))

