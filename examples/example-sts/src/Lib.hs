{-# LANGUAGE LambdaCase #-}
module Lib
    ( run
    ) where

import qualified Lattest.Model.Automaton as Aut
import qualified Lattest.Model.Alphabet as Alph
import           Lattest.Model.Alphabet(IOAct(In, Out), Suspended (..), GateValue (..))
import           Lattest.Model.Symbolic.Expr
import qualified Data.Set as Set
import Lattest.Adapter.StandardAdapters
import Lattest.Exec.StandardTestControllers
import Lattest.Exec.Testing(runSTSTester)
import Lattest.Model.BoundedMonad(Det)
import Lattest.Model.StandardAutomata
import Lattest.SMT
import qualified Data.Dependent.Map as DMap
import qualified Data.Map as Map

pvar, xvar :: Variable Double
pvar = InteractionVariable "p" FloatType
xvar = LocationVariable "x" FloatType

stsExample :: IOSTS Det Int String String
stsExample =
    let p = sVar pvar
        x = sVar xvar
        water = Alph.SymInteract (In "water") [Some pvar]
        ok = Alph.SymInteract (Out "ok") [Some pvar]
        coffee = Alph.SymInteract (Out "coffee") []
        waterGuard = 1 .<= p .&& p .<= 10
        waterAssign = assignment [xvar =: x .+ p]
        okGuard = x .== p
        coffeeGuard = x .>= 15
        initConf = return 0
        Just switches = detSymTransFromRel
          [(0,water,waterGuard,waterAssign,1)
          ,(0,coffee,coffeeGuard,noAssignment,2)
          ,(1,ok,okGuard,noAssignment,0)
          ]
    in mkAutomaton initConf switches

stsExampleInitAssign :: Valuation
stsExampleInitAssign = Valuation $ DMap.singleton xvar (Constant 0)

model :: SuspSTSIntrpDet Int String String
model = interpretSTSQuiescent stsExample stsExampleInitAssign

-- To speed up the CI; stop after we see 'coffee' (instead of observing a trailing list of delta's)
stopOnCoffee :: StopCondition STSSuspDet Int String String ()
stopOnCoffee = stopCondition () f
  where
    f () _ (GateValue (Out (OutSusp "coffee")) []) m = do
      print m
      return Nothing
    f _ _ _ _ = return (Just ())

run :: IO ()
run = do
    putStrLn "connecting to SUT..."
    let quiesenceMillis = 600
    let delayMillis = 150
     -- the adapter connects, with explicit typing because it should know how to parse incoming data
    adap <- connectJSONSocketAdapterAcceptingInputs >>= withQuiescenceMillis quiesenceMillis >>= withInputDelayMillis delayMillis >>= asSymbolicSuspAdapter
                 :: IO (Adapter (Alph.IOSuspGateValue String String) (Maybe (Alph.GateValue String)))

    putStrLn "starting test..."
    let nrSteps = 50
        probabilityOfWaitForOutput = 0.1
        randomSeed = 456
        extraSolutions = 2
        testSelector = randomDataOrWaitForOutputTestSelectorFromSeed extraSolutions randomSeed probabilityOfWaitForOutput
                        `untilCondition` stopAfterSteps nrSteps
                        `untilCondition` stopOnCoffee
                        `observingOnly` traceObserver
                        `andObserving` stateObserver
                        `andObserving` inconclusiveStateObserver
    (verdict, (observed, maybeMq)) <- runSTSTester model testSelector adap

    putStrLn $ "verdict: " ++ show verdict
    putStrLn $ "observed: " ++ show observed
    putStrLn $ "final state: " ++ show maybeMq
