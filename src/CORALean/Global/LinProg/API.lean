module

public import CORALean.Global.SupportFunction.SupportFunction
public import CORALean.Global.LinProg.Duality
public import CORALean.Global.SupportFunction.Composition
public import CORALean.Global.LinProg.Simplex
public import CORALean.Global.LinProg.Farkas
public import CORALean.Global.LinProg.LinearProgram
public import CORALean.Global.LinProg.LinprogFloat
public import CORALean.Global.LinProg.HalfspaceRows
public import CORALean.Global.LinProg.HalfspacePrograms
public import CORALean.Global.LinProg.HalfspaceCompact
public import CORALean.Global.LinProg.HostConZonotope
public import CORALean.Global.LinProg.FactorPrograms
public import CORALean.Global.LinProg.Certify.API
public import CORALean.Global.LinProg.ExactConZonotope
public import CORALean.Global.LinProg.ExactOfHost

/-!
# Linear programming, collected

The LP machinery behind the bounds of `Global/SupportFunction`: `Duality` produces
a `SupportBound` from a solver's dual solution (weak duality), `Farkas` characterizes
infeasibility and containment of polytopes, and `Simplex` is the solver — unverified,
and the one thing here nothing else relies on being right. `LinprogFloat` is CORA.cpp's dense
solver in its order, for comparing CORA.cpp with, as untrusted as `Simplex`; `Certify` checks its
answers exactly and keeps what the check proves: a lower bound, a feasible point, emptiness.
-/
