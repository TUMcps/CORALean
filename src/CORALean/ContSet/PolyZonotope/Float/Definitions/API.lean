module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.Fiber
public import CORALean.ContSet.PolyZonotope.Float.Definitions.SubsRel
public import CORALean.ContSet.PolyZonotope.Float.Definitions.ContainsAt
public import CORALean.ContSet.PolyZonotope.Float.Definitions.Tracks

/-!
# What a float polynomial zonotope's term lists mean

`subsRel` relates a list of float terms to an exact one: the bracket each coefficient carries.
`fiber` is the set of points a polynomial zonotope has at one value of its dependent factors,
`ContainsAt` a point at the values of both kinds of factors, and `Tracks` says that an image keeps
the generators of a set in front, at the same values.
-/
