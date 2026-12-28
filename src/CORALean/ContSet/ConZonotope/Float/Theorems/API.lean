module

public import CORALean.ContSet.ConZonotope.Float.Theorems.AbsorbRoundingNominal
public import CORALean.ContSet.ConZonotope.Float.Theorems.AbsorbRoundingOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.AnchorSlabOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.Basic
public import CORALean.ContSet.ConZonotope.Float.Theorems.BoundDotDualLe
public import CORALean.ContSet.ConZonotope.Float.Theorems.BoundDotLe
public import CORALean.ContSet.ConZonotope.Float.Theorems.BoundDotWeightsLe
public import CORALean.ContSet.ConZonotope.Float.Theorems.BoxSubset
public import CORALean.ContSet.ConZonotope.Float.Theorems.CartProdExact
public import CORALean.ContSet.ConZonotope.Float.Theorems.CompactExact
public import CORALean.ContSet.ConZonotope.Float.Theorems.ConIntersectOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.ContainsPointSound
public import CORALean.ContSet.ConZonotope.Float.Theorems.ConvexHullSubsetLinComb
public import CORALean.ContSet.ConZonotope.Float.Theorems.CubMapMergedOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.CubMapOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.CutFloatOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.DualBoundLe
public import CORALean.ContSet.ConZonotope.Float.Theorems.EmptyExact
public import CORALean.ContSet.ConZonotope.Float.Theorems.EncloseSharedOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.ExcessHPolytopeSound
public import CORALean.ContSet.ConZonotope.Float.Theorems.FourierMotzkinBoundsOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.FourierMotzkinIterOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.FourierMotzkinPassOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.FourierMotzkinPassesOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.IntersectHPolytopeFactorsNone
public import CORALean.ContSet.ConZonotope.Float.Theorems.IntersectHPolytopeFactorsOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.IntersectHPolytopeOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.IntersectStripOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.IntersectionOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.IsDisjointHPolytopeLPSound
public import CORALean.ContSet.ConZonotope.Float.Theorems.IsDisjointLPSound
public import CORALean.ContSet.ConZonotope.Float.Theorems.IsFullDimSound
public import CORALean.ContSet.ConZonotope.Float.Theorems.IsequalSound
public import CORALean.ContSet.ConZonotope.Float.Theorems.LinCombOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemInterior
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.ConZonotope.Float.Theorems.MinkDiffVOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.MtimesNominalErr
public import CORALean.ContSet.ConZonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.OperandFactors
public import CORALean.ContSet.ConZonotope.Float.Theorems.OriginExact
public import CORALean.ContSet.ConZonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.ProjectOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.QuadMapOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.QuadMapTriOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.ReduceLiftByOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.ReduceOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.ReindexExact
public import CORALean.ContSet.ConZonotope.Float.Theorems.RepresentsaEmptySetSound
public import CORALean.ContSet.ConZonotope.Float.Theorems.RescaleIterFloatOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.RescaleOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.SplitOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.SplitWithOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.ToSetEqNominal
public import CORALean.ContSet.ConZonotope.Float.Theorems.UnionSubsetLinComb
public import CORALean.ContSet.ConZonotope.Float.Theorems.ZeroFeasibleNonempty

/-!
# What the float `ConZonotope` guarantees

Each operation encloses what the exact one does. The constraints cost nothing to
carry through `plus`, padding being exact, nor through `linComb`, where
weighting a row halves its right-hand side and halving is exact too; in both the
only rounding is the center's, and the box absorbs it as a zonotope's does.
`MemNominalSet` is how each of them reads the nominal half of a point.
-/
