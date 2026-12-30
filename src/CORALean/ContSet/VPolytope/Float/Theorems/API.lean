module

public import CORALean.ContSet.VPolytope.Float.Theorems.MemRows
public import CORALean.ContSet.VPolytope.Float.Theorems.RowsConvex
public import CORALean.ContSet.VPolytope.Float.Theorems.CheckWeightsSound
public import CORALean.ContSet.VPolytope.Float.Theorems.CheckSumSound
public import CORALean.ContSet.VPolytope.Float.Theorems.CheckSeparatedSound
public import CORALean.ContSet.VPolytope.Float.Theorems.CheckNearSound
public import CORALean.ContSet.VPolytope.Float.Theorems.CheckFarSound
public import CORALean.ContSet.VPolytope.Float.Theorems.HasNoVertexIff
public import CORALean.ContSet.VPolytope.Float.Theorems.Basic
public import CORALean.ContSet.VPolytope.Float.Theorems.BoundDotLe
public import CORALean.ContSet.VPolytope.Float.Theorems.CenterBoxMeets
public import CORALean.ContSet.VPolytope.Float.Theorems.ToSetEmptySet
public import CORALean.ContSet.VPolytope.Float.Theorems.ConvHullOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.EnclosePointsExact
public import CORALean.ContSet.VPolytope.Float.Theorems.IntersectionOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.IntersectionCutOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.IsFullDimSound
public import CORALean.ContSet.VPolytope.Float.Theorems.LinCombOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.MatPolytopeExact
public import CORALean.ContSet.VPolytope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.NominalEq
public import CORALean.ContSet.VPolytope.Float.Theorems.NominalLinComb
public import CORALean.ContSet.VPolytope.Float.Theorems.OriginExact
public import CORALean.ContSet.VPolytope.Float.Theorems.PlusOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.ProjectHighDimOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.ProjectOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.MemColumnGap
public import CORALean.ContSet.VPolytope.Float.Theorems.ConvexToSet
public import CORALean.ContSet.VPolytope.Float.Theorems.VecExact
public import CORALean.ContSet.VPolytope.Float.Theorems.UnvecExact
public import CORALean.ContSet.VPolytope.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.MatMulOuter
public import CORALean.ContSet.VPolytope.Float.Theorems.MpowerOuter

/-!
# What the float `VPolytope` guarantees

Each operation encloses what the exact one does. `plus` and `mtimes` go through
`toSet_subset_add`, which is the only fact about vertex descriptions a float
layer needs: moving every vertex by something a convex box admits moves the hull
by no more.
-/
