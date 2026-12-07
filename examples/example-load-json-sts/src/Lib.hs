module Lib
    ( run
    ) where

import           Lattest.Adapter.StandardAdapters
import           Lattest.Model.Alphabet (IOSuspGateValue, GateValue)
import           Lattest.Model.StandardAutomata
import           Lattest.Exec.Testing(runTester)
import           Lattest.Exec.StandardTestControllers
import           Lattest.Util.STSJSONParser (stsFromJSONFile)

run :: IO ()
run = do
    putStrLn "loading STS from JSON..."
    result <- stsFromJSONFile "toy_example_sts_coffee.json"
    (_, sts, _, _, initVal, _, _) <- case result of
        Left  err -> error $ "failed to parse STS JSON: " ++ err
        Right r   -> return r

    let model = interpretSTSQuiescentFree sts initVal

    putStrLn "starting SMT solver..."

    putStrLn "connecting to SUT..."
    let quiescenceMillis = 300
        delayMillis = 100
    adap <- connectJSONSocketAdapterAcceptingInputs
                >>= withQuiescenceMillis quiescenceMillis
                >>= withInputDelayMillis delayMillis
                >>= asSymbolicSuspAdapter
                    :: IO (Adapter (IOSuspGateValue String String) (Maybe (GateValue String)))

    -- NOTE: These tests are expected to fail; the spec was constructed to depict how overlapping guards work
    putStrLn "starting test..."
    let nrSteps = 50
        probabilityOfWaitForOutput = 0.0
        randomSeed = 456
        extraSolutions = 5
        testSelector =
            randomDataOrWaitForOutputTestSelectorFromSeed extraSolutions randomSeed probabilityOfWaitForOutput
            `untilCondition` stopAfterSteps nrSteps
            `observingOnly` traceObserver
            `andObserving` stateObserver
            `andObserving` inconclusiveStateObserver
    (verdict, (observed, maybeMq)) <- runTester model testSelector adap

    putStrLn $ "verdict: " ++ show verdict
    putStrLn $ "observed: " ++ show observed
    putStrLn $ "final state: " ++ show maybeMq
