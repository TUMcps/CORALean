module

public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
public import CORALean.Global.LinProg.Certify.Operations.WithBoundRows

/-!
# The solver's answer checked: the operations, collected

How the solver reads the arrays of a program (`Basic`), `LinProg.certify`, which runs the solver and
keeps of its answer what an exact check proves, and the programs it is handed at a scalar with a
guarantee: bounds as rows (`withBoundRows`), a polytope and a box (`ofHalfspaces`).
-/
