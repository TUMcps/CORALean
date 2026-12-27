module

public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.Certify.Operations.CertifyAffine
public import CORALean.Global.LinProg.Certify.Operations.CertifyExact
public import CORALean.Global.LinProg.Certify.Operations.ExtremePointsCertified
public import CORALean.Global.LinProg.Certify.Operations.HullWeights
public import CORALean.Global.LinProg.Certify.Operations.InHullCertified
public import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
public import CORALean.Global.LinProg.Certify.Operations.SolveIndexed
public import CORALean.Global.LinProg.Certify.Operations.SolveIndexedCertify
public import CORALean.Global.LinProg.Certify.Operations.SolveQ
public import CORALean.Global.LinProg.Certify.Operations.WithBoundRows
public import CORALean.Global.LinProg.Certify.Operations.KeepRowsCertified
public import CORALean.Global.LinProg.Certify.Operations.ScaleRows

/-!
# The solver's answer checked: the operations, collected

How the solver reads the arrays of a program (`Basic`), `LinProg.certifyExact`, which runs the
solver and keeps of its answer what an exact check proves (`certify`; `certifyAffine` for an affine
image), and the programs it is handed at a scalar with a
guarantee: bounds as rows (`withBoundRows`), a polytope and a box (`ofHalfspaces`).
-/
