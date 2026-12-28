module

public import CORALean.ContSet.ConZonotope.Float.Operations.AbsorbRounding
public import CORALean.ContSet.ConZonotope.Float.Operations.AnchorSlab
public import CORALean.ContSet.ConZonotope.Float.Operations.Basic
public import CORALean.ContSet.ConZonotope.Float.Operations.BoundDotDual
public import CORALean.ContSet.ConZonotope.Float.Operations.BoundDotWeights
public import CORALean.ContSet.ConZonotope.Float.Operations.CartProd
public import CORALean.ContSet.ConZonotope.Float.Operations.Compact
public import CORALean.ContSet.ConZonotope.Float.Operations.ConIntersect
public import CORALean.ContSet.ConZonotope.Float.Operations.ContainsPoint
public import CORALean.ContSet.ConZonotope.Float.Operations.CubMap
public import CORALean.ContSet.ConZonotope.Float.Operations.CubMapMerged
public import CORALean.ContSet.ConZonotope.Float.Operations.CutFloat
public import CORALean.ContSet.ConZonotope.Float.Operations.DualBound
public import CORALean.ContSet.ConZonotope.Float.Operations.Empty
public import CORALean.ContSet.ConZonotope.Float.Operations.EncloseShared
public import CORALean.ContSet.ConZonotope.Float.Operations.ExcessHPolytope
public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinBounds
public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinIter
public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinPass
public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinPasses
public import CORALean.ContSet.ConZonotope.Float.Operations.InteriorCert
public import CORALean.ContSet.ConZonotope.Float.Operations.InteriorMargin
public import CORALean.ContSet.ConZonotope.Float.Operations.IntersectHPolytope
public import CORALean.ContSet.ConZonotope.Float.Operations.IntersectHPolytopeFactors
public import CORALean.ContSet.ConZonotope.Float.Operations.IntersectStrip
public import CORALean.ContSet.ConZonotope.Float.Operations.Intersection
public import CORALean.ContSet.ConZonotope.Float.Operations.IsDisjointHPolytopeLP
public import CORALean.ContSet.ConZonotope.Float.Operations.IsDisjointLP
public import CORALean.ContSet.ConZonotope.Float.Operations.IsFullDim
public import CORALean.ContSet.ConZonotope.Float.Operations.Isequal
public import CORALean.ContSet.ConZonotope.Float.Operations.KsiIterativeFloat
public import CORALean.ContSet.ConZonotope.Float.Operations.LiftEq
public import CORALean.ContSet.ConZonotope.Float.Operations.LinComb
public import CORALean.ContSet.ConZonotope.Float.Operations.LinCombGDiff
public import CORALean.ContSet.ConZonotope.Float.Operations.LinCombSameCenter
public import CORALean.ContSet.ConZonotope.Float.Operations.Materialise
public import CORALean.ContSet.ConZonotope.Float.Operations.MinkDiffV
public import CORALean.ContSet.ConZonotope.Float.Operations.Mtimes
public import CORALean.ContSet.ConZonotope.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.ConZonotope.Float.Operations.MtimesNominal
public import CORALean.ContSet.ConZonotope.Float.Operations.MtimesNominalErr
public import CORALean.ContSet.ConZonotope.Float.Operations.Origin
public import CORALean.ContSet.ConZonotope.Float.Operations.Plus
public import CORALean.ContSet.ConZonotope.Float.Operations.Project
public import CORALean.ContSet.ConZonotope.Float.Operations.QuadBilDown
public import CORALean.ContSet.ConZonotope.Float.Operations.QuadMap
public import CORALean.ContSet.ConZonotope.Float.Operations.QuadMapCDown
public import CORALean.ContSet.ConZonotope.Float.Operations.QuadMapCUp
public import CORALean.ContSet.ConZonotope.Float.Operations.QuadMapDep
public import CORALean.ContSet.ConZonotope.Float.Operations.QuadMapGDiff
public import CORALean.ContSet.ConZonotope.Float.Operations.QuadMapGDown
public import CORALean.ContSet.ConZonotope.Float.Operations.QuadMapGUp
public import CORALean.ContSet.ConZonotope.Float.Operations.QuadMapTri
public import CORALean.ContSet.ConZonotope.Float.Operations.Reduce
public import CORALean.ContSet.ConZonotope.Float.Operations.ReduceLiftBy
public import CORALean.ContSet.ConZonotope.Float.Operations.Reindex
public import CORALean.ContSet.ConZonotope.Float.Operations.RepresentsaEmptySet
public import CORALean.ContSet.ConZonotope.Float.Operations.Rescale
public import CORALean.ContSet.ConZonotope.Float.Operations.RescaleIterFloat
public import CORALean.ContSet.ConZonotope.Float.Operations.Split
public import CORALean.ContSet.ConZonotope.Float.Operations.SplitWith
public import CORALean.ContSet.ConZonotope.Float.Operations.SupportBound
public import CORALean.ContSet.ConZonotope.Float.Operations.ZeroFeasible

/-!
# What the float `ConZonotope` computes

`plus` keeps the constraints, padding each onto the wider coefficient space, and
rounds only the center. `linComb` keeps them too, weighting each side's rows and
unit box by the interpolation parameter; halving is exact, so the only rounding
is the center's and the center generator's. `reduce` keeps them as CORA does, as
over ℝ: Girard's rule on the lifted zonotope `[G; Aₑ]`, the box rounded up.

`mtimes` keeps the constraints, which sit on the coefficients, and pays the rounding of center and
generators into the box as `Zonotope.mtimes` does. `intersection` copies both
operands' constraints and writes the agreement rows, whose right-hand side is the
one thing it computes: an interval holding every difference of the two nominal
points their error boxes allow, rounded outward.

`boundDot` bounds a direction by a dual certificate of the coefficient program,
weights from `HPolytope.dualWeights`, checked in rounded arithmetic with the unit
box paying for the residual: sound at every weight, an upper bound only.
`isDisjointLP` asks the same simplex for a separating direction and checks it with
two such bounds: `true` proves the sets disjoint, `false` decides nothing.
-/
