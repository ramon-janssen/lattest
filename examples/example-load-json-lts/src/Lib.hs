module Lib
    ( run
    ) where

import           Lattest.Adapter.StandardAdapters
import           Lattest.Model.Alphabet (IOSuspAct)
import           Lattest.Model.StandardAutomata
import           Lattest.Exec.Testing(runTester)
import           Lattest.Exec.StandardTestControllers
import           Lattest.Util.LTSJSONParser (ltsFromJSONFile)

run :: IO ()
run = do
    putStrLn "loading LTS from JSON..."
    result <- ltsFromJSONFile "lts.json"
    (_, lts) <- case result of
        Left  err -> error $ "failed to parse LTS JSON: " ++ err
        Right r   -> return r

    let model = interpretQuiescentConcreteFree lts

    putStrLn "connecting to SUT..."
    let quiescenceMillis = 300
        delayMillis = 100
    adap <- connectJSONSocketAdapterAcceptingInputs
                >>= withQuiescenceMillis quiescenceMillis
                >>= withInputDelayMillis delayMillis
                    :: IO (Adapter (IOSuspAct String String) (Maybe String))

    -- NOTE: These tests are expected to fail; the spec was constructed to depict how overlapping guards work
    putStrLn "starting test..."
    let nrSteps = 50
        randomSeed = 456
        testSelector =
            randomTestSelectorFromSeed randomSeed
            `untilCondition` stopAfterSteps nrSteps
            `observingOnly` traceObserver
            `andObserving` stateObserver
            `andObserving` inconclusiveStateObserver
    (verdict, (observed, maybeMq)) <- runTester model testSelector adap

    putStrLn $ "verdict: " ++ show verdict
    putStrLn $ "observed: " ++ show observed
    putStrLn $ "final state: " ++ show maybeMq

