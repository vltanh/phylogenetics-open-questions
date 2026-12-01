module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `PaperName/`
-- (`Basic/`, `External/` and the paper's library) and the paper's Solution in `palomar/`, but no
-- Challenge, which holds a copy of the paper's definitions under the library's names. Generate the
-- lines with
--   { find PaperName -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- With several papers (references/multi-paper.md), `find ProjectName` in place of `find PaperName`
-- lists every paper's modules and `Common/`, and the second `find` every paper's Solution.
import all QuartetApprox.AnchorGroups
import all QuartetApprox.AnchorInput
import all QuartetApprox.AnchorMachineApprox
import all QuartetApprox.AnchorQueries
import all QuartetApprox.AnchorTransfer
import all QuartetApprox.AnchoredDistance
import all QuartetApprox.Backbone
import all QuartetApprox.BlockSampling
import all QuartetApprox.BoundedWords
import all QuartetApprox.Bounds
import all QuartetApprox.Charging
import all QuartetApprox.Colours
import all QuartetApprox.ComputableContext
import all QuartetApprox.Context
import all QuartetApprox.Corrections
import all QuartetApprox.CrownContext
import all QuartetApprox.CrownGroups
import all QuartetApprox.Decomposition
import all QuartetApprox.Decorations
import all QuartetApprox.Defs
import all QuartetApprox.EdgeSeparation
import all QuartetApprox.Errors
import all QuartetApprox.ExplicitLocalRouting
import all QuartetApprox.Extension
import all QuartetApprox.FiniteControl
import all QuartetApprox.Geometry
import all QuartetApprox.IndividualRequest
import all QuartetApprox.LocalSolver
import all QuartetApprox.MachineAnchorBody
import all QuartetApprox.MachineAnchorBodyDefs
import all QuartetApprox.MachineAnchorBodySemantics
import all QuartetApprox.MachineAnchorCandidate
import all QuartetApprox.MachineAnchorCandidateFrame
import all QuartetApprox.MachineAnchorChooseOrder
import all QuartetApprox.MachineAnchorDecoder
import all QuartetApprox.MachineAnchorDispatch
import all QuartetApprox.MachineAnchorEnumerate
import all QuartetApprox.MachineAnchorFinish
import all QuartetApprox.MachineAnchorFourth
import all QuartetApprox.MachineAnchorFourthData
import all QuartetApprox.MachineAnchorFourthFrame
import all QuartetApprox.MachineAnchorGroupLoop
import all QuartetApprox.MachineAnchorGroupsData
import all QuartetApprox.MachineAnchorLookup
import all QuartetApprox.MachineAnchorLoopsDefs
import all QuartetApprox.MachineAnchorPreprocess
import all QuartetApprox.MachineAnchorQuadLoops
import all QuartetApprox.MachineAnchorSecond
import all QuartetApprox.MachineAnchorSetup
import all QuartetApprox.MachineAnchorStreams
import all QuartetApprox.MachineAnchorTags
import all QuartetApprox.MachineAnchorThird
import all QuartetApprox.MachineCompiler
import all QuartetApprox.MachineCompilerDelete
import all QuartetApprox.MachineCompilerFiles
import all QuartetApprox.MachineCompilerInput
import all QuartetApprox.MachineCompilerPolynomial
import all QuartetApprox.MachineCompilerPop
import all QuartetApprox.MachineCompilerPush
import all QuartetApprox.MachineCompilerReturn
import all QuartetApprox.MachineCompilerRuntime
import all QuartetApprox.MachineCompilerSeek
import all QuartetApprox.MachineCompilerShift
import all QuartetApprox.MachineCompilerSimulation
import all QuartetApprox.MachineCompilerWords
import all QuartetApprox.MachineCopy
import all QuartetApprox.MachineExact
import all QuartetApprox.MachineInput
import all QuartetApprox.MachineLemmas
import all QuartetApprox.MachinePatch
import all QuartetApprox.MachinePop
import all QuartetApprox.MachineProgram
import all QuartetApprox.MachineRegisters
import all QuartetApprox.MachineReturn
import all QuartetApprox.MachineShift
import all QuartetApprox.MachineStay
import all QuartetApprox.MachineTape
import all QuartetApprox.MachineWordArrayGet
import all QuartetApprox.MachineWordArrayRead
import all QuartetApprox.MachineWordArrayWrite
import all QuartetApprox.MachineWordArrayWriteDefs
import all QuartetApprox.MachineWordArrayWriteWalks
import all QuartetApprox.MachineWordBits
import all QuartetApprox.MachineWordBounds
import all QuartetApprox.MachineWordBranch
import all QuartetApprox.MachineWordCall
import all QuartetApprox.MachineWordCallDefs
import all QuartetApprox.MachineWordCallFresh
import all QuartetApprox.MachineWordCallInput
import all QuartetApprox.MachineWordCallOutput
import all QuartetApprox.MachineWordCallRun
import all QuartetApprox.MachineWordCallSteps
import all QuartetApprox.MachineWordChoose
import all QuartetApprox.MachineWordCompare
import all QuartetApprox.MachineWordCopy
import all QuartetApprox.MachineWordCopyInto
import all QuartetApprox.MachineWordEval
import all QuartetApprox.MachineWordFamily
import all QuartetApprox.MachineWordGuard
import all QuartetApprox.MachineWordLists
import all QuartetApprox.MachineWordPrimitives
import all QuartetApprox.MachineWordRange
import all QuartetApprox.MachineWordRangeFold
import all QuartetApprox.MachineWordRangeProgram
import all QuartetApprox.MachineWordRangeSetup
import all QuartetApprox.MachineWordRegisters
import all QuartetApprox.MachineWordRepeat
import all QuartetApprox.MachineWordRuns
import all QuartetApprox.MachineWordSequence
import all QuartetApprox.MachineWordSimple
import all QuartetApprox.MachineWordStreamLoop
import all QuartetApprox.MachineWordSubroutine
import all QuartetApprox.MachineWordUnary
import all QuartetApprox.MachineWordWrite
import all QuartetApprox.MinCutApprox
import all QuartetApprox.MinCutAugment
import all QuartetApprox.MinCutBasics
import all QuartetApprox.MinCutCapacities
import all QuartetApprox.MinCutFinite
import all QuartetApprox.MinCutFlow
import all QuartetApprox.MinCutGlobal
import all QuartetApprox.MinCutLoss
import all QuartetApprox.MinCutMaxFlow
import all QuartetApprox.MinCutReach
import all QuartetApprox.MinCutSize
import all QuartetApprox.MinCutTree
import all QuartetApprox.MinCutWordAdd
import all QuartetApprox.MinCutWordAdvance
import all QuartetApprox.MinCutWordAdvanceBounds
import all QuartetApprox.MinCutWordAdvanceData
import all QuartetApprox.MinCutWordAdvanceRun
import all QuartetApprox.MinCutWordArray
import all QuartetApprox.MinCutWordAugmentCounter
import all QuartetApprox.MinCutWordAugmentCounterFrame
import all QuartetApprox.MinCutWordAugmentEdge
import all QuartetApprox.MinCutWordAugmentEdgeData
import all QuartetApprox.MinCutWordAugmentFlow
import all QuartetApprox.MinCutWordAugmentMatrix
import all QuartetApprox.MinCutWordAugmentMatrixData
import all QuartetApprox.MinCutWordAugmentMatrixRun
import all QuartetApprox.MinCutWordAugmentPath
import all QuartetApprox.MinCutWordAugmentPathBody
import all QuartetApprox.MinCutWordAugmentPathDefs
import all QuartetApprox.MinCutWordAugmentPathRun
import all QuartetApprox.MinCutWordAugmentRead
import all QuartetApprox.MinCutWordBackendMachine
import all QuartetApprox.MinCutWordCandidate
import all QuartetApprox.MinCutWordCapacityBody
import all QuartetApprox.MinCutWordCapacityCell
import all QuartetApprox.MinCutWordCapacityData
import all QuartetApprox.MinCutWordCapacityDecode
import all QuartetApprox.MinCutWordCapacityFold
import all QuartetApprox.MinCutWordCapacityGate
import all QuartetApprox.MinCutWordCapacityLookup
import all QuartetApprox.MinCutWordCapacityLoops
import all QuartetApprox.MinCutWordCapacityMatrix
import all QuartetApprox.MinCutWordCapacityPair
import all QuartetApprox.MinCutWordCapacityParse
import all QuartetApprox.MinCutWordCapacityScalar
import all QuartetApprox.MinCutWordCapacityScalarDefs
import all QuartetApprox.MinCutWordCount
import all QuartetApprox.MinCutWordDepthFirst
import all QuartetApprox.MinCutWordDepthFirstDefs
import all QuartetApprox.MinCutWordEligible
import all QuartetApprox.MinCutWordEncoding
import all QuartetApprox.MinCutWordFetch
import all QuartetApprox.MinCutWordFetchRun
import all QuartetApprox.MinCutWordFind
import all QuartetApprox.MinCutWordForest
import all QuartetApprox.MinCutWordFound
import all QuartetApprox.MinCutWordGate
import all QuartetApprox.MinCutWordGlobal
import all QuartetApprox.MinCutWordGlobalBody
import all QuartetApprox.MinCutWordGlobalData
import all QuartetApprox.MinCutWordGlobalLoop
import all QuartetApprox.MinCutWordGlobalProcess
import all QuartetApprox.MinCutWordGlobalProgress
import all QuartetApprox.MinCutWordGlobalSave
import all QuartetApprox.MinCutWordGlobalSaved
import all QuartetApprox.MinCutWordGlobalSelect
import all QuartetApprox.MinCutWordGlobalSelectDefs
import all QuartetApprox.MinCutWordGrowData
import all QuartetApprox.MinCutWordGrowRun
import all QuartetApprox.MinCutWordInitializeData
import all QuartetApprox.MinCutWordInitializeMatrix
import all QuartetApprox.MinCutWordInitializePaths
import all QuartetApprox.MinCutWordInitializeRepeat
import all QuartetApprox.MinCutWordInitializeRepeatRun
import all QuartetApprox.MinCutWordLabels
import all QuartetApprox.MinCutWordLabelsMinimum
import all QuartetApprox.MinCutWordLeafEmit
import all QuartetApprox.MinCutWordLocalBounds
import all QuartetApprox.MinCutWordLocalCut
import all QuartetApprox.MinCutWordLocalCutDefs
import all QuartetApprox.MinCutWordLocalCutPrefix
import all QuartetApprox.MinCutWordLocalCutSaved
import all QuartetApprox.MinCutWordLocalParse
import all QuartetApprox.MinCutWordLocalParseBounded
import all QuartetApprox.MinCutWordLocalParseCount
import all QuartetApprox.MinCutWordLocalParseFields
import all QuartetApprox.MinCutWordLocalParsePhase
import all QuartetApprox.MinCutWordLocalStorage
import all QuartetApprox.MinCutWordMatrix
import all QuartetApprox.MinCutWordMaxFlow
import all QuartetApprox.MinCutWordMaxFlowAttempt
import all QuartetApprox.MinCutWordMaxFlowCode
import all QuartetApprox.MinCutWordMaxFlowData
import all QuartetApprox.MinCutWordMaxFlowInitialize
import all QuartetApprox.MinCutWordMaxFlowLoop
import all QuartetApprox.MinCutWordMaxFlowMath
import all QuartetApprox.MinCutWordMaxFlowPrepare
import all QuartetApprox.MinCutWordMaxFlowReact
import all QuartetApprox.MinCutWordMaxFlowSaved
import all QuartetApprox.MinCutWordPartition
import all QuartetApprox.MinCutWordPartitionData
import all QuartetApprox.MinCutWordPartitionEmit
import all QuartetApprox.MinCutWordPartitionFilter
import all QuartetApprox.MinCutWordPartitionFilterCheck
import all QuartetApprox.MinCutWordPartitionFilterEmit
import all QuartetApprox.MinCutWordPartitionFilterGate
import all QuartetApprox.MinCutWordPartitionFilterLoop
import all QuartetApprox.MinCutWordPartitionFilterParse
import all QuartetApprox.MinCutWordPartitionLayout
import all QuartetApprox.MinCutWordPartitionMember
import all QuartetApprox.MinCutWordPartitionMemberBody
import all QuartetApprox.MinCutWordPartitionMemberLoop
import all QuartetApprox.MinCutWordPartitionMetadata
import all QuartetApprox.MinCutWordPartitionOps
import all QuartetApprox.MinCutWordPartitionPack
import all QuartetApprox.MinCutWordPartitionPrepend
import all QuartetApprox.MinCutWordPartitionPresence
import all QuartetApprox.MinCutWordPartitionStages
import all QuartetApprox.MinCutWordPartitionVertex
import all QuartetApprox.MinCutWordPartitionVertexBody
import all QuartetApprox.MinCutWordPartitionVertexFrame
import all QuartetApprox.MinCutWordPartitionVertexLoop
import all QuartetApprox.MinCutWordProblem
import all QuartetApprox.MinCutWordRangePrefix
import all QuartetApprox.MinCutWordReach
import all QuartetApprox.MinCutWordReachBody
import all QuartetApprox.MinCutWordReachData
import all QuartetApprox.MinCutWordReachSaved
import all QuartetApprox.MinCutWordReadAt
import all QuartetApprox.MinCutWordRemember
import all QuartetApprox.MinCutWordSolver
import all QuartetApprox.MinCutWordStackPush
import all QuartetApprox.MinCutWordStackRead
import all QuartetApprox.MinCutWordSweep
import all QuartetApprox.MinCutWordSweepBody
import all QuartetApprox.MinCutWordSweepData
import all QuartetApprox.MinCutWordSweepRow
import all QuartetApprox.MinCutWordTreeBody
import all QuartetApprox.MinCutWordTreeDispatch
import all QuartetApprox.MinCutWordTreeEvaluate
import all QuartetApprox.MinCutWordTreeFetch
import all QuartetApprox.MinCutWordTreeFork
import all QuartetApprox.MinCutWordTreeForkAgenda
import all QuartetApprox.MinCutWordTreeIO
import all QuartetApprox.MinCutWordTreeLeaf
import all QuartetApprox.MinCutWordTreeSplit
import all QuartetApprox.MinCutWordWrite
import all QuartetApprox.Models
import all QuartetApprox.Paper
import all QuartetApprox.Prediction
import all QuartetApprox.ProfileRequests
import all QuartetApprox.ProjectedRouting
import all QuartetApprox.QuartetDistance
import all QuartetApprox.QuartetPatterns
import all QuartetApprox.QuartetRestriction
import all QuartetApprox.Relabeling
import all QuartetApprox.RequestRelabeling
import all QuartetApprox.RequestSanitizer
import all QuartetApprox.Rerooting
import all QuartetApprox.RootedBounds
import all QuartetApprox.RootedCandidate
import all QuartetApprox.RootedMachineApprox
import all QuartetApprox.Routing
import all QuartetApprox.SanitizedDecomposition
import all QuartetApprox.SmallTrees
import all QuartetApprox.TreeCodec
import all QuartetApprox.TreeEnumeration
import all QuartetApprox.TreeQueries
import all QuartetApprox.TreeWordAnchorCalls
import all QuartetApprox.TreeWordAnchorClass
import all QuartetApprox.TreeWordAnchorEvaluate
import all QuartetApprox.TreeWordAnchorLayout
import all QuartetApprox.TreeWordAnchorLoop
import all QuartetApprox.TreeWordAnchorPolynomial
import all QuartetApprox.TreeWordAnchorProgram
import all QuartetApprox.TreeWordAnchorReady
import all QuartetApprox.TreeWordAnchorSetup
import all QuartetApprox.TreeWordBackbone
import all QuartetApprox.TreeWordBackboneAnchors
import all QuartetApprox.TreeWordBackboneCompression
import all QuartetApprox.TreeWordBackboneData
import all QuartetApprox.TreeWordBackboneEdges
import all QuartetApprox.TreeWordBackboneWitness
import all QuartetApprox.TreeWordBranchRuns
import all QuartetApprox.TreeWordCandidateBounds
import all QuartetApprox.TreeWordCandidateClock
import all QuartetApprox.TreeWordCandidateProgram
import all QuartetApprox.TreeWordCandidateSoundnessBound
import all QuartetApprox.TreeWordCandidateSoundnessCongr
import all QuartetApprox.TreeWordCandidateSoundnessCorrections
import all QuartetApprox.TreeWordCandidateSoundnessCorrectionsData
import all QuartetApprox.TreeWordCandidateSoundnessCorrectionsEncoding
import all QuartetApprox.TreeWordCandidateSoundnessCorrectionsTuples
import all QuartetApprox.TreeWordCandidateSoundnessCorrectionsWitness
import all QuartetApprox.TreeWordCandidateSoundnessValid
import all QuartetApprox.TreeWordChain
import all QuartetApprox.TreeWordChainPrefix
import all QuartetApprox.TreeWordClassAt
import all QuartetApprox.TreeWordClassData
import all QuartetApprox.TreeWordClassLocal
import all QuartetApprox.TreeWordClassesAnchor
import all QuartetApprox.TreeWordClassesEmit
import all QuartetApprox.TreeWordClassesExtra
import all QuartetApprox.TreeWordClassesLayout
import all QuartetApprox.TreeWordClassesLeaf
import all QuartetApprox.TreeWordClassesLoop
import all QuartetApprox.TreeWordClassesLoopBody
import all QuartetApprox.TreeWordClassesLoopClock
import all QuartetApprox.TreeWordClassesLoopData
import all QuartetApprox.TreeWordClassesLoopInvariant
import all QuartetApprox.TreeWordClassesLoopOutput
import all QuartetApprox.TreeWordClassesLoopRun
import all QuartetApprox.TreeWordClassesPredict
import all QuartetApprox.TreeWordClassify
import all QuartetApprox.TreeWordClearList
import all QuartetApprox.TreeWordConstant
import all QuartetApprox.TreeWordCorrection
import all QuartetApprox.TreeWordCorrectionData
import all QuartetApprox.TreeWordCorrectionLayout
import all QuartetApprox.TreeWordCorrectionModel
import all QuartetApprox.TreeWordCorrectionRuns
import all QuartetApprox.TreeWordCorrectionStep
import all QuartetApprox.TreeWordEncodeSaved
import all QuartetApprox.TreeWordEnumerate
import all QuartetApprox.TreeWordEnumerateClock
import all QuartetApprox.TreeWordEnumerateData
import all QuartetApprox.TreeWordEnumerateLayout
import all QuartetApprox.TreeWordEnumerateRuns
import all QuartetApprox.TreeWordEnumerateTuples
import all QuartetApprox.TreeWordFiniteDecode
import all QuartetApprox.TreeWordFlag
import all QuartetApprox.TreeWordGlobalBest
import all QuartetApprox.TreeWordGlobalBlock
import all QuartetApprox.TreeWordGlobalBody
import all QuartetApprox.TreeWordGlobalCandidate
import all QuartetApprox.TreeWordGlobalCertifiedSource
import all QuartetApprox.TreeWordGlobalCode
import all QuartetApprox.TreeWordGlobalEnvironment
import all QuartetApprox.TreeWordGlobalEvaluate
import all QuartetApprox.TreeWordGlobalEvaluateCode
import all QuartetApprox.TreeWordGlobalFamily
import all QuartetApprox.TreeWordGlobalFinite
import all QuartetApprox.TreeWordGlobalGuard
import all QuartetApprox.TreeWordGlobalGuardCompare
import all QuartetApprox.TreeWordGlobalGuardData
import all QuartetApprox.TreeWordGlobalGuardRun
import all QuartetApprox.TreeWordGlobalHistory
import all QuartetApprox.TreeWordGlobalHistoryData
import all QuartetApprox.TreeWordGlobalInitial
import all QuartetApprox.TreeWordGlobalLayout
import all QuartetApprox.TreeWordGlobalLoops
import all QuartetApprox.TreeWordGlobalLoopsData
import all QuartetApprox.TreeWordGlobalLoopsDecode
import all QuartetApprox.TreeWordGlobalLoopsDecodeData
import all QuartetApprox.TreeWordGlobalLoopsDecodeRegisters
import all QuartetApprox.TreeWordGlobalLoopsDecodeSlices
import all QuartetApprox.TreeWordGlobalLoopsDecodeTuples
import all QuartetApprox.TreeWordGlobalLoopsLayout
import all QuartetApprox.TreeWordGlobalMinimum
import all QuartetApprox.TreeWordGlobalOutput
import all QuartetApprox.TreeWordGlobalProgram
import all QuartetApprox.TreeWordGlobalQuality
import all QuartetApprox.TreeWordGlobalScore
import all QuartetApprox.TreeWordGlobalStartup
import all QuartetApprox.TreeWordGlobalTemplates
import all QuartetApprox.TreeWordInspect
import all QuartetApprox.TreeWordInstall
import all QuartetApprox.TreeWordInstallBounds
import all QuartetApprox.TreeWordInstallBuildFork
import all QuartetApprox.TreeWordInstallBuildLeaf
import all QuartetApprox.TreeWordInstallCopy
import all QuartetApprox.TreeWordInstallCoreDefs
import all QuartetApprox.TreeWordInstallCoreRun
import all QuartetApprox.TreeWordInstallCoreSteps
import all QuartetApprox.TreeWordInstallCoreTrace
import all QuartetApprox.TreeWordInstallData
import all QuartetApprox.TreeWordInstallFetch
import all QuartetApprox.TreeWordInstallForkTail
import all QuartetApprox.TreeWordInstallForkTailComplete
import all QuartetApprox.TreeWordInstallFull
import all QuartetApprox.TreeWordInstallLeaf
import all QuartetApprox.TreeWordInstallLists
import all QuartetApprox.TreeWordInstallMarker
import all QuartetApprox.TreeWordInstallMeaning
import all QuartetApprox.TreeWordInstallNode
import all QuartetApprox.TreeWordInstallParse
import all QuartetApprox.TreeWordInstallPlug
import all QuartetApprox.TreeWordInstallProgram
import all QuartetApprox.TreeWordInstallRun
import all QuartetApprox.TreeWordInstallSourceBounds
import all QuartetApprox.TreeWordInstallerCall
import all QuartetApprox.TreeWordLeaf
import all QuartetApprox.TreeWordLocalBackend
import all QuartetApprox.TreeWordLocalBackendSource
import all QuartetApprox.TreeWordLocalCollection
import all QuartetApprox.TreeWordLocalCollectionClock
import all QuartetApprox.TreeWordLocalCollectionData
import all QuartetApprox.TreeWordLocalFamily
import all QuartetApprox.TreeWordLocalInput
import all QuartetApprox.TreeWordLocalPack
import all QuartetApprox.TreeWordLocalPipeline
import all QuartetApprox.TreeWordLocalStore
import all QuartetApprox.TreeWordLocalWireFrame
import all QuartetApprox.TreeWordLocalWirePieces
import all QuartetApprox.TreeWordLocalWireProgram
import all QuartetApprox.TreeWordMask
import all QuartetApprox.TreeWordMaskLeaf
import all QuartetApprox.TreeWordMaskTest
import all QuartetApprox.TreeWordMinimum
import all QuartetApprox.TreeWordOriginalCall
import all QuartetApprox.TreeWordPredict
import all QuartetApprox.TreeWordPredictEdge
import all QuartetApprox.TreeWordPredictEdges
import all QuartetApprox.TreeWordPredictOrder
import all QuartetApprox.TreeWordPredictOrderData
import all QuartetApprox.TreeWordPredictPair
import all QuartetApprox.TreeWordPredictPairQuery
import all QuartetApprox.TreeWordPredictPairs
import all QuartetApprox.TreeWordPredictQuery
import all QuartetApprox.TreeWordPredictSelect
import all QuartetApprox.TreeWordPredictSetup
import all QuartetApprox.TreeWordPredictValue
import all QuartetApprox.TreeWordPresence
import all QuartetApprox.TreeWordProfileBody
import all QuartetApprox.TreeWordProfileData
import all QuartetApprox.TreeWordProfileGuard
import all QuartetApprox.TreeWordProfileLookup
import all QuartetApprox.TreeWordProfileLoops
import all QuartetApprox.TreeWordProfileMatch
import all QuartetApprox.TreeWordQuartet
import all QuartetApprox.TreeWordQuery
import all QuartetApprox.TreeWordRelabel
import all QuartetApprox.TreeWordRequest
import all QuartetApprox.TreeWordRequestPack
import all QuartetApprox.TreeWordRootedScoreCall
import all QuartetApprox.TreeWordRootedSetup
import all QuartetApprox.TreeWordRootedSetupData
import all QuartetApprox.TreeWordRootedSetupPrepare
import all QuartetApprox.TreeWordRootedSetupProperties
import all QuartetApprox.TreeWordRootedSetupRuns
import all QuartetApprox.TreeWordRootedSetupSeeds
import all QuartetApprox.TreeWordRouteBelow
import all QuartetApprox.TreeWordRouteBody
import all QuartetApprox.TreeWordRouteBodyFidelity
import all QuartetApprox.TreeWordRouteBounds
import all QuartetApprox.TreeWordRouteClasses
import all QuartetApprox.TreeWordRouteData
import all QuartetApprox.TreeWordRouteEmit
import all QuartetApprox.TreeWordRouteEmitFrame
import all QuartetApprox.TreeWordRouteFidelity
import all QuartetApprox.TreeWordRouteField
import all QuartetApprox.TreeWordRouteFrame
import all QuartetApprox.TreeWordRouteGuard
import all QuartetApprox.TreeWordRouteLocal
import all QuartetApprox.TreeWordRouteLoops
import all QuartetApprox.TreeWordRouteProgram
import all QuartetApprox.TreeWordRouteReady
import all QuartetApprox.TreeWordRouteRecord
import all QuartetApprox.TreeWordRouteRequests
import all QuartetApprox.TreeWordRouteScope
import all QuartetApprox.TreeWordRouteStream
import all QuartetApprox.TreeWordRouteStreamData
import all QuartetApprox.TreeWordScore
import all QuartetApprox.TreeWordScoreBody
import all QuartetApprox.TreeWordScoreData
import all QuartetApprox.TreeWordScoreGuard
import all QuartetApprox.TreeWordScoreLoops
import all QuartetApprox.TreeWordScoreQuad
import all QuartetApprox.TreeWordSkip
import all QuartetApprox.TreeWordTagRead
import all QuartetApprox.TreeWordTemplate
import all QuartetApprox.TreeWordTemplateBelow
import all QuartetApprox.TreeWordTemplateIndex
import all QuartetApprox.TreeWordTemplateLabels
import all QuartetApprox.TreeWordTemplateMatching
import all QuartetApprox.TreeWordTemplatePredict
import all QuartetApprox.TreeWordTripleBody
import all QuartetApprox.TreeWordTripleData
import all QuartetApprox.TreeWordTripleGuard
import all QuartetApprox.TreeWordTripleLoops
import all QuartetApprox.TreeWordTripleScore
import all QuartetApprox.TreeWordTripleStreamData
import all QuartetApprox.TreeWordTuplePayload
import all QuartetApprox.TreeWordVertexBody
import all QuartetApprox.TreeWordVertexData
import all QuartetApprox.TreeWordVertexEmit
import all QuartetApprox.TreeWordVertexFrame
import all QuartetApprox.TreeWordVertexInput
import all QuartetApprox.TreeWordVertexLoops
import all QuartetApprox.TreeWordWriteUnary
import all QuartetApprox.Trees
import all QuartetApprox.Triples
import all QuartetApprox.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

To adapt: generate the `import all` lines, fill in the three lists, and set `isLibraryModule`:
with one paper, every module under the root `PaperName` but the Challenge; with several, the root
`ProjectName` and each paper's Solution module.
Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Weighted Min-Cut-Split recursive bound, Byrka–Guillemot–Jansson 2010", ``QuartetApprox.MinCut.recursive_approximation),
   ("Concrete Min-Cut-Split tree", ``QuartetApprox.MinCut.minCutTree_approximation)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Theorem 1", ``QuartetApprox.anchored_approx),
   ("Lemma 2", ``QuartetApprox.good_backbone),
   ("Lemma 3", ``QuartetApprox.weighted_decomposition),
   ("Theorem 4", ``QuartetApprox.dense_rooted),
   ("Theorem 5", ``QuartetApprox.quartet_linear)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/PaperName/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``QuartetApproxChallenge.quartet_witness, ``QuartetApproxChallenge.cover_bound, ``QuartetApproxChallenge.low_anchor, ``QuartetApproxChallenge.transfer, ``QuartetApproxChallenge.edge_interval, ``QuartetApproxChallenge.pair_samples, ``QuartetApproxChallenge.repair_sample, ``QuartetApproxChallenge.substitution, ``QuartetApproxChallenge.edge_stability, ``QuartetApproxChallenge.chain_charge, ``QuartetApproxChallenge.local_sum, ``QuartetApproxChallenge.literal_factor, ``QuartetApproxChallenge.anchored_approx, ``QuartetApproxChallenge.good_backbone, ``QuartetApproxChallenge.weighted_decomposition, ``QuartetApproxChallenge.dense_rooted, ``QuartetApproxChallenge.quartet_linear]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `PaperName` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`QuartetApprox).isPrefixOf m && m != `QuartetApprox.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
