module

public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.Certify.Operations.CertifyAffine
public import CORALean.Global.LinProg.Certify.Operations.CertifyExact
public import CORALean.Global.LinProg.Certify.Operations.ContainedCertified
public import CORALean.Global.LinProg.Certify.Operations.EqualCertified
public import CORALean.Global.LinProg.Certify.Operations.ExtremePointsCertified
public import CORALean.Global.LinProg.Certify.Operations.FactorCheck
public import CORALean.Global.LinProg.Certify.Operations.HeldCertified
public import CORALean.Global.LinProg.Certify.Operations.HostContainsCertified
public import CORALean.Global.LinProg.Certify.Operations.HostIsFullDimCertified
public import CORALean.Global.LinProg.Certify.Operations.HullWeights
public import CORALean.Global.LinProg.Certify.Operations.InHullCertified
public import CORALean.Global.LinProg.Certify.Operations.InteriorCertified
public import CORALean.Global.LinProg.Certify.Operations.KeepRowsCertified
public import CORALean.Global.LinProg.Certify.Operations.MemberCertified
public import CORALean.Global.LinProg.Certify.Operations.NegativeDirection
public import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
public import CORALean.Global.LinProg.Certify.Operations.PointsCertified
public import CORALean.Global.LinProg.Certify.Operations.RatBelow
public import CORALean.Global.LinProg.Certify.Operations.RefutesBox
public import CORALean.Global.LinProg.Certify.Operations.RepairFactors
public import CORALean.Global.LinProg.Certify.Operations.RepairRows
public import CORALean.Global.LinProg.Certify.Operations.RowFollows
public import CORALean.Global.LinProg.Certify.Operations.RowsPointsCertified
public import CORALean.Global.LinProg.Certify.Operations.ScaleRows
public import CORALean.Global.LinProg.Certify.Operations.SimplexQ
public import CORALean.Global.LinProg.Certify.Operations.SolveIndexed
public import CORALean.Global.LinProg.Certify.Operations.SolveIndexedCertify
public import CORALean.Global.LinProg.Certify.Operations.SolveQ
public import CORALean.Global.LinProg.Certify.Operations.WithBoundRows

/-!
# The solver's answer checked: the operations, collected

How the solver reads the arrays of a program (`Basic`), `LinProg.certifyExact`, which runs the
solver and keeps of its answer what an exact check proves (`certify`; `certifyAffine` for an affine
image), and the programs it is handed at a scalar with a
guarantee: bounds as rows (`withBoundRows`), a polytope and a box (`ofHalfspaces`).
-/
