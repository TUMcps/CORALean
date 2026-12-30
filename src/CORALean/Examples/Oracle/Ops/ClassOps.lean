import CORALean.Examples.Oracle.Ops.CheckOps
import CORALean.Examples.Oracle.Ops.AnalyzerOps
import CORALean.Examples.Oracle.Ops.CapsuleOps
import CORALean.Examples.Oracle.Ops.ConPolyZonoOps
import CORALean.Examples.Oracle.Ops.ConZonotopeOps
import CORALean.Examples.Oracle.Ops.ConZonotopeProgramOps
import CORALean.Examples.Oracle.Ops.ConversionOps
import CORALean.Examples.Oracle.Ops.EllipsoidOps
import CORALean.Examples.Oracle.Ops.EllipsoidVerdictOps
import CORALean.Examples.Oracle.Ops.EmptySetOps
import CORALean.Examples.Oracle.Ops.FiniteSignalOps
import CORALean.Examples.Oracle.Ops.FloatPrimitivesOps
import CORALean.Examples.Oracle.Ops.FullspaceOps
import CORALean.Examples.Oracle.Ops.GlobalOps
import CORALean.Examples.Oracle.Ops.HybridOps
import CORALean.Examples.Oracle.Ops.IntervalMatrixOps
import CORALean.Examples.Oracle.Ops.KrylovOps
import CORALean.Examples.Oracle.Ops.LevelSetOps
import CORALean.Examples.Oracle.Ops.LinProbSysOps
import CORALean.Examples.Oracle.Ops.LinParamSysOps
import CORALean.Examples.Oracle.Ops.LinearSysDTOps
import CORALean.Examples.Oracle.Ops.LinearSysOps
import CORALean.Examples.Oracle.Ops.VerifySearchOps
import CORALean.Examples.Oracle.Ops.LogicOps
import CORALean.Examples.Oracle.Ops.MatPolytopeOps
import CORALean.Examples.Oracle.Ops.MatZonotopeOps
import CORALean.Examples.Oracle.Ops.NeurNetContrSysOps
import CORALean.Examples.Oracle.Ops.NnOps
import CORALean.Examples.Oracle.Ops.NnSystemOps
import CORALean.Examples.Oracle.Ops.NonlinDASysOps
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.OnlineAnalyzerOps
import CORALean.Examples.Oracle.Ops.InnerStepOps
import CORALean.Examples.Oracle.Ops.BackReachOps
import CORALean.Examples.Oracle.Ops.ParamStepOps
import CORALean.Examples.Oracle.Ops.OutputModelOps
import CORALean.Examples.Oracle.Ops.NonlinearReachDTOps
import CORALean.Examples.Oracle.Ops.PartitionOps
import CORALean.Examples.Oracle.Ops.MarkovChainOps
import CORALean.Examples.Oracle.Ops.IsequalOps
import CORALean.Examples.Oracle.Ops.RandPointOps
import CORALean.Examples.Oracle.Ops.RoadOps
import CORALean.Examples.Oracle.Ops.ObjectBuildOps
import CORALean.Examples.Oracle.Ops.QueryOps
import CORALean.Examples.Oracle.Ops.SystemBuildOps
import CORALean.Examples.Oracle.Ops.PolyZonotopeOps
import CORALean.Examples.Oracle.Ops.PolyZonotopeOps2
import CORALean.Examples.Oracle.Ops.PolygonOps
import CORALean.Examples.Oracle.Ops.PolytopeOps
import CORALean.Examples.Oracle.Ops.PolytopeProgramOps
import CORALean.Examples.Oracle.Ops.ProbZonotopeOps
import CORALean.Examples.Oracle.Ops.ResetOps
import CORALean.Examples.Oracle.Ops.ResetSoundOps
import CORALean.Examples.Oracle.Ops.RtlOps
import CORALean.Examples.Oracle.Ops.SignalOps
import CORALean.Examples.Oracle.Ops.SparseMatrixOps
import CORALean.Examples.Oracle.Ops.FalsifyRunOps
import CORALean.Examples.Oracle.Ops.SameFunctionOps
import CORALean.Examples.Oracle.Ops.SpectraShadowOps
import CORALean.Examples.Oracle.Ops.SpectraShadowVerdictOps
import CORALean.Examples.Oracle.Ops.SpecificationOps
import CORALean.Examples.Oracle.Ops.StlIntervalOps
import CORALean.Examples.Oracle.Ops.StlOps
import CORALean.Examples.Oracle.Ops.SyntaxTreeOps
import CORALean.Examples.Oracle.Ops.TaylmOps
import CORALean.Examples.Oracle.Ops.VnnLibOps
import CORALean.Examples.Oracle.Ops.ZonoBundleOps

/-!
# The class prefixes of the further set classes

`handleClassOp cls name` routes `"<cls>.<name>"` to the class's handler file; `classOpNames` lists
every served name, for `ping` and for the unknown-op error.

## Inputs
* none

## Output
* the names served, or the response fields of an op
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       02-November-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every `"<cls>.<name>"` the further classes serve. -/
@[noinline]
def classOpNames : List String :=
  checkOpNames ++ conZonotopeOpNames.map ("conZonotope." ++ ·) ++
  conZonotopeProgramOpNames.map ("conZonotope." ++ ·) ++
  conPolyZonoOpNames.map ("conPolyZono." ++ ·) ++
  (polyZonotopeOpNames ++ polyZonotopeOpNames2).map ("polyZonotope." ++ ·) ++
  zonoBundleOpNames.map ("zonoBundle." ++ ·) ++
  probZonotopeOpNames.map ("probZonotope." ++ ·) ++ taylmOpNames.map ("taylm." ++ ·) ++
  polytopeOpNames.map ("polytope." ++ ·) ++ polytopeProgramOpNames.map ("polytope." ++ ·) ++
  polygonOpNames.map ("polygon." ++ ·) ++
  ellipsoidOpNames.map ("ellipsoid." ++ ·) ++
  ellipsoidVerdictOpNames.map ("ellipsoid." ++ ·) ++
  capsuleOpNames.map ("capsule." ++ ·) ++ emptySetOpNames.map ("emptySet." ++ ·) ++
  fullspaceOpNames.map ("fullspace." ++ ·) ++ intervalMatrixOpNames.map ("intervalMatrix." ++ ·) ++
  matZonotopeOpNames.map ("matZonotope." ++ ·) ++ matPolytopeOpNames.map ("matPolytope." ++ ·) ++
  spectraShadowOpNames.map ("spectraShadow." ++ ·) ++
  spectraShadowVerdictOpNames.map ("spectraShadow." ++ ·) ++
  linProbSysOpNames.map ("linProbSys." ++ ·) ++
  specificationOpNames.map ("specification." ++ ·) ++ stlOpNames.map ("stl." ++ ·) ++
  stlIntervalOpNames.map ("stlInterval." ++ ·) ++
  -- the truth values and the logic signals
  kleeneOpNames.map ("kleene." ++ ·) ++ fourValuedOpNames.map ("fourValued." ++ ·) ++
  pointSegmentSignalOpNames.map ("pointSegmentSignal." ++ ·) ++
  kleeneSignalOpNames.map ("kleeneSignal." ++ ·) ++
  fourValuedSignalOpNames.map ("fourValuedSignal." ++ ·) ++
  tentativeKleeneSignalOpNames.map ("tentativeKleeneSignal." ++ ·) ++
  finiteSignalOpNames.map ("finiteSignal." ++ ·) ++
  floatPrimitivesOpNames.map ("floatPrimitives." ++ ·) ++
  levelSetOpNames.map ("levelSet." ++ ·) ++ syntaxTreeOpNames.map ("syntaxTree." ++ ·) ++
  finiteKleeneSignalBuilderOpNames.map ("finiteKleeneSignalBuilder." ++ ·) ++
  atomicPropositionOpNames.map ("atomicProposition." ++ ·) ++
  rtlOpNames.map ("rtl." ++ ·) ++
  trajectoryAnalyzerOpNames.map ("trajectoryAnalyzer." ++ ·) ++
  reachSetAnalyzerOpNames.map ("reachSetAnalyzer." ++ ·) ++
  onlineReachSetAnalyzerOpNames.map ("onlineReachSetAnalyzer." ++ ·) ++
  -- the systems and the networks
  linearSysOpNames.map ("linearSys." ++ ·) ++
  verifySearchOpNames.map ("linearSys." ++ ·) ++ krylovOpNames.map ("krylov." ++ ·) ++
  linearSysDTOpNames.map ("linearSysDT." ++ ·) ++ outputModelOpNames ++
  nonlinearReachDTOpNames ++
  locationOpNames.map ("location." ++ ·) ++
  linearResetOpNames.map ("linearReset." ++ ·) ++
  linearResetSoundOpNames.map ("linearReset." ++ ·) ++
  nonlinearResetOpNames.map ("nonlinearReset." ++ ·) ++
  nonlinearResetBoxOpNames.map ("nonlinearReset." ++ ·) ++
  parallelHybridAutomatonOpNames.map ("parallelHybridAutomaton." ++ ·) ++
  linParamSysOpNames.map ("linParamSys." ++ ·) ++ nonlinearSysOpNames.map ("nonlinearSys." ++ ·) ++
  nonlinDASysOpNames.map ("nonlinDASys." ++ ·) ++
  transitionOpNames.map ("transition." ++ ·) ++
  transitionSoundOpNames.map ("transition." ++ ·) ++
  hybridAutomatonOpNames.map ("hybridAutomaton." ++ ·) ++
  intervalConversionNames.map ("interval." ++ ·) ++
  zonotopeConversionNames.map ("zonotope." ++ ·) ++ nnLayerOpNames.map ("nnLayer." ++ ·) ++
  neuralNetworkOpNames.map ("neuralNetwork." ++ ·) ++ nnSystemOpNames.map ("neuralNetwork." ++ ·) ++
  neurNetContrSysOpNames.map ("neurNetContrSys." ++ ·) ++ globalOpNames.map ("global." ++ ·) ++
  sparseMatrixOpNames.map ("sparseMatrix." ++ ·) ++ partitionOpNames.map ("partition." ++ ·)
  -- the discrete dynamics
  ++ markovChainOpNames.map ("markovChain." ++ ·) ++ systemBuildOpNames ++ objectBuildOpNames ++
    paramStepOpNames ++ innerStepOpNames ++ backReachOpNames ++
    isequalOpNames ++ sameFunctionOpNames ++ falsifyRunOpNames ++ randPointOpNames ++
      roadOpNames.map ("road." ++ ·) ++ queryOpNames.map ("query." ++ ·) ++
        vnnLibOpNames.map ("vnnlib." ++ ·)

/-- `"<cls>.<name>"` at the scalar `dops` names; `none` if the class does not serve it. -/
@[noinline, nospecialize]
def handleClassOp {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]
    (dops : DtypeOps 𝕋) (cls name : String) (req : Json) :
    Option (Except String (List (String × Json))) :=
  match cls with
  -- the sets
  | "conZonotope" => (handleConZonotopeOp dops name req).orElse fun _ =>
    handleConZonotopeProgramOp dops name req
  | "conPolyZono" => handleConPolyZonoOp dops name req
  | "polyZonotope" => (handleRandPointOp dops cls name req).orElse fun _ =>
    (handlePolyZonotopeOp dops name req).orElse fun _ =>
    handlePolyZonotopeOp2 dops name req
  | "zonoBundle" => handleZonoBundleOp dops name req
  | "probZonotope" => handleProbZonotopeOp dops name req
  | "taylm" => handleTaylmOp dops name req
  | "polytope" => (handlePolytopeOp dops name req).orElse fun _ =>
    handlePolytopeProgramOp dops name req
  | "polygon" => handlePolygonOp dops name req
  -- the convex sets with a verdict of their own, and those that draw points
  | "ellipsoid" => (handleEllipsoidOp dops name req).orElse fun _ =>
    handleEllipsoidVerdictOp dops name req
  | "capsule" => (handleRandPointOp dops cls name req).orElse fun _ =>
    handleCapsuleOp dops name req
  | "spectraShadow" => (handleSpectraShadowOp dops name req).orElse fun _ =>
    handleSpectraShadowVerdictOp dops name req
  | "emptySet" => (handleRandPointOp dops cls name req).orElse fun _ =>
    handleEmptySetOp dops name req
  | "fullspace" => handleFullspaceOp dops name req
  -- the matrices
  | "intervalMatrix" => handleIntervalMatrixOp dops name req
  | "matZonotope" => handleMatZonotopeOp dops name req
  | "matPolytope" => handleMatPolytopeOp dops name req
  -- the solvers
  | "global" => handleGlobalOp dops name req
  -- the queries of every class
  | "query" => handleQueryOp dops name req
  | "sparseMatrix" => handleSparseMatrixOp dops name req
  | "partition" => handlePartitionOp dops name req
  | "markovChain" => handleMarkovChainOp dops name req
  | "road" => handleRoadOp dops name req
  -- the dynamics, flat and hybrid
  | "linearSys" => (handleIsequalOp dops cls name req).orElse fun _ =>
    (handleBackReachOp dops name req).orElse fun _ =>
    (handleLinearSysOp dops name req).orElse fun _ =>
    (handleVerifySearchOp dops name req).orElse fun _ =>
    handleOutputModelOp dops cls name req
  | "linearSysDT" => (handleLinearSysDTOp dops name req).orElse fun _ =>
    handleOutputModelOp dops cls name req
  -- the discrete-time and ARX systems
  | "linearARX" | "nonlinearARX" | "nonlinearSysDT" =>
    (handleFalsifyRunOp dops cls name req).orElse fun _ =>
    (handleOutputModelOp dops cls name req).orElse fun _ =>
    (handleNonlinearReachDTOp dops cls name req).orElse fun _ =>
    handleSystemBuildOp dops cls name req
  | "krylov" => handleKrylovOp dops name req
  | "location" => (handleIsequalOp dops cls name req).orElse fun _ =>
    (handleLocationOp dops name req).orElse fun _ =>
    handleObjectBuildOp dops cls name req
  -- the resets and the components of a hybrid automaton
  | "linearReset" => (handleIsequalOp dops cls name req).orElse fun _ =>
    (handleLinearResetOp dops name req).orElse fun _ =>
    handleLinearResetSoundOp dops name req
  | "nonlinearReset" => (handleSameFunctionOp dops cls name req).orElse fun _ =>
    (handleNonlinearResetOp dops name req).orElse fun _ =>
    (handleNonlinearResetBoxOp dops name req).orElse fun _ =>
    handleSystemBuildOp dops cls name req
  | "parallelHybridAutomaton" => (handleIsequalOp dops cls name req).orElse fun _ =>
    handleParallelHybridAutomatonOp dops name req
  | "linParamSys" => (handleLinParamSysOp dops name req).orElse fun _ =>
    (handleParamStepOp dops cls name req).orElse fun _ =>
    handleObjectBuildOp dops cls name req
  | "linProbSys" => (handleLinProbSysOp dops name req).orElse fun _ =>
    handleObjectBuildOp dops cls name req
  | "nonlinearSys" => (handleSameFunctionOp dops cls name req).orElse fun _ =>
    (handleFalsifyRunOp dops cls name req).orElse fun _ =>
    (handleInnerStepOp dops name req).orElse fun _ =>
    handleNonlinearSysOp dops name req
  | "nonlinDASys" => (handleNonlinDASysOp dops name req).orElse fun _ =>
    handleSystemBuildOp dops cls name req
  -- the parametric steps, the transitions and the automata
  | "nonlinParamSys" => (handleParamStepOp dops cls name req).orElse fun _ =>
    handleSystemBuildOp dops cls name req
  | "transition" => (handleIsequalOp dops cls name req).orElse fun _ =>
    (handleTransitionOp dops name req).orElse fun _ =>
    handleTransitionSoundOp dops name req
  | "hybridAutomaton" => (handleIsequalOp dops cls name req).orElse fun _ =>
    (handleHybridAutomatonOp dops name req).orElse fun _ =>
    handleObjectBuildOp dops cls name req
  | "specification" => handleSpecificationOp dops name req
  | "stl" => handleStlOp dops name req
  | "stlInterval" => handleStlIntervalOp dops name req
  -- the truth values and the logic signals
  | "kleene" => handleKleeneOp name req
  | "fourValued" => handleFourValuedOp name req
  | "pointSegmentSignal" => handlePointSegmentSignalOp dops name req
  | "kleeneSignal" => handleKleeneSignalOp dops name req
  | "fourValuedSignal" => handleFourValuedSignalOp dops name req
  | "tentativeKleeneSignal" => handleTentativeKleeneSignalOp dops name req
  | "finiteSignal" => handleFiniteSignalOp dops name req
  | "floatPrimitives" => handleFloatPrimitivesOp dops name req
  | "levelSet" => ((handleSameFunctionOp dops cls name req).orElse fun _ =>
    handleLevelSetOp dops name req).orElse fun _ => handleSystemBuildOp dops cls name req
  | "syntaxTree" => handleSyntaxTreeOp dops name req
  | "finiteKleeneSignalBuilder" => handleFiniteKleeneSignalBuilderOp dops name req
  | "atomicProposition" => handleAtomicPropositionOp dops name req
  -- the temporal logic of reachable sets and the analyzers
  | "rtl" => handleRtlOp dops name req
  | "trajectoryAnalyzer" => handleTrajectoryAnalyzerOp dops name req
  | "reachSetAnalyzer" => handleReachSetAnalyzerOp dops name req
  | "onlineReachSetAnalyzer" => handleOnlineReachSetAnalyzerOp dops name req
  -- the networks
  | "nnLayer" => handleNnLayerOp dops name req
  | "neuralNetwork" => (handleNeuralNetworkOp dops name req).orElse fun _ =>
    handleNnSystemOp dops name req
  | "vnnlib" => handleVnnLibOp dops name req
  | "neurNetContrSys" => (handleNeurNetContrSysOp dops name req).orElse fun _ =>
    handleSystemBuildOp dops cls name req
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
