module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.AppendU2X
public import CORALean.ContDynamics.NeurNetContrSys.Operations.Augment
public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentNonlin
public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentTree
public import CORALean.ContDynamics.NeurNetContrSys.Operations.CartProd
public import CORALean.ContDynamics.NeurNetContrSys.Operations.Basic
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlLayerPropagate
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlNetEnclose
public import CORALean.ContDynamics.NeurNetContrSys.Operations.FalsifyTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.Joint
public import CORALean.ContDynamics.NeurNetContrSys.Operations.Project
public import CORALean.ContDynamics.NeurNetContrSys.Operations.Reach
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachFloatChecked
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachNonlinFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachOrder
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachUnion
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachUnionFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachWith
public import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifyFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlNetEnclosePoly
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachNonlinPolyFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachPolyTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.HalvesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.CheckReachFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifySplitFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifyTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifyPolyTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.SimulateRk4Float

/-!
# What `NeurNetContrSys` computes

`ReachWith`, [1, Alg. 2] at any plant: the network's image of the set reached so far, stacked
under it, reached as the extended state `[x; u]` of a control period by an algorithm the caller
supplies, and projected back. `Reach` is it at a linear plant, the period reached by
`LinearSys`'s own machinery on the `Augment`ed system, the external inputs `U_ext` entering through
its input matrix, the product and projection `CartProd`
and `Project`; `ReachFloat` is `Reach` at float zonotopes, on `AugmentFloat`.
`ReachNonlinFloat` is the loop at a nonlinear plant (`AugmentNonlin`, `AppendU2X`): CORA's
`linReach` loop in each period of the augmented plant, from the joint set of the state and the
network's output, `ReachTreesFloat` it at a plant given by dynamics trees (`AugmentTree`) and a
`ControlNet` (`ControlNetEnclose`); `ReachNonlinPolyFloat` and `ReachPolyTreesFloat` are the two on
polynomial zonotopes (`ControlNetEnclosePoly`). `ReachOrder`/`ReachUnion` are
`Instances`' Taylor order and `SetUnion`. `Basic` holds the plant's input `[a; e]` (`input`, built
by `joinInput`), the split of an input matrix (`leftCols`, `rightCols`) and the loop in which the
network drives every input (`ofFull`).

## References

* [1] [N. Kochdumper, C. Schilling, M. Althoff and S. Bak. "Open- and Closed-Loop Neural Network
      Verification using Polynomial Zonotopes". arXiv preprint arXiv:2207.02715,
      2022.](../../../../../references/2022/kochdumper-arxiv-nn-polyzono.md)
-/
