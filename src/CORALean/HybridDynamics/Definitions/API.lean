module

public import CORALean.HybridDynamics.Definitions.ExprAutomaton
public import CORALean.HybridDynamics.Definitions.ExprSoundOptions
public import CORALean.HybridDynamics.Definitions.TrajectoryErrorSets
public import CORALean.HybridDynamics.Definitions.Transition
public import CORALean.HybridDynamics.Definitions.Location
public import CORALean.HybridDynamics.Definitions.IsInvariant
public import CORALean.HybridDynamics.Definitions.IsInvariantOn
public import CORALean.HybridDynamics.Definitions.ReachSetExact
public import CORALean.HybridDynamics.Definitions.IsRunUntil
public import CORALean.HybridDynamics.Definitions.IsRunUntilDwell
public import CORALean.HybridDynamics.Definitions.ReachQueue
public import CORALean.HybridDynamics.Definitions.Encloses
public import CORALean.HybridDynamics.Definitions.IsUrgentRun
public import CORALean.HybridDynamics.Definitions.UrgentReachSetAtExact
public import CORALean.HybridDynamics.Definitions.NonlinearResetArg
public import CORALean.HybridDynamics.Definitions.NonlinearReset
public import CORALean.HybridDynamics.Definitions.NonlinearResetFloatModel
public import CORALean.HybridDynamics.Definitions.NonlinHybridAutomaton
public import CORALean.HybridDynamics.Definitions.ConstFlowHitSet
public import CORALean.HybridDynamics.Definitions.CheckFlow
public import CORALean.HybridDynamics.Definitions.FlowTube
public import CORALean.HybridDynamics.Definitions.GuardIntersectZonoGirard
public import CORALean.HybridDynamics.Definitions.GuardMethod
public import CORALean.HybridDynamics.Definitions.HitSet
public import CORALean.HybridDynamics.Definitions.SdcInput
public import CORALean.HybridDynamics.Definitions.HitHessian
public import CORALean.HybridDynamics.Definitions.HitHessianNum
public import CORALean.HybridDynamics.Definitions.HitJacobian
public import CORALean.HybridDynamics.Definitions.HitPoint
public import CORALean.HybridDynamics.Definitions.ResetTaylor
public import CORALean.HybridDynamics.Definitions.IdentHA
public import CORALean.HybridDynamics.Definitions.ResolveSource
public import CORALean.HybridDynamics.Definitions.HitEnclosure
public import CORALean.HybridDynamics.Definitions.HybridSoundOptions
public import CORALean.HybridDynamics.Definitions.HybridSystem
public import CORALean.HybridDynamics.Definitions.EnclosesStays
public import CORALean.HybridDynamics.Definitions.GuardRegion
public import CORALean.HybridDynamics.Definitions.RegionAutomaton
public import CORALean.HybridDynamics.Definitions.RegionOptions
public import CORALean.HybridDynamics.Definitions.SoundQueue
public import CORALean.HybridDynamics.Definitions.LevelSetOfTrees
public import CORALean.HybridDynamics.Definitions.NonlinearResetOfDynExpr
public import CORALean.HybridDynamics.Definitions.StoredAutomaton
public import CORALean.HybridDynamics.Definitions.StoredSame
public import CORALean.HybridDynamics.Definitions.StoredWellFormed
public import CORALean.HybridDynamics.Definitions.StoredWithin

/-!
# What a hybrid automaton means

A location is an invariant, `LinearSys` dynamics with their whole equation, the input and
disturbance sets they draw from, and a list of outgoing transitions; a transition is a guard, an
affine reset and a target. `IsInvariant`/`IsInvariantOn` state that a family of sets holds it, the
latter per jump count; `ReachSetExact` names what a run quantifies over.

`RegionAutomaton` has flows given by expressions and a `GuardRegion`, a polytope or a level set, for
every invariant and guard; `RegionOptions` are the options of its reach over polynomial zonotopes.
-/
