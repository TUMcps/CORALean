module

public import CORALean.Global.LinProg.Certify.Theorems.CertifyAffineSound
public import CORALean.Global.LinProg.Certify.Theorems.CertifyExactRounded
public import CORALean.Global.LinProg.Certify.Theorems.CertifyExactSound
public import CORALean.Global.LinProg.Certify.Theorems.CertifySound
public import CORALean.Global.LinProg.Certify.Theorems.ExtremePointsCertifiedExact
public import CORALean.Global.LinProg.Certify.Theorems.HullWeightsSound
public import CORALean.Global.LinProg.Certify.Theorems.InHullCertifiedSound
public import CORALean.Global.LinProg.Certify.Theorems.OfHalfspacesFeasible
public import CORALean.Global.LinProg.Certify.Theorems.SolveIndexedCertifyEncloses
public import CORALean.Global.LinProg.Certify.Theorems.WithBoundRowsFeasible
public import CORALean.Global.LinProg.Certify.Theorems.KeepRowsCertifiedExact
public import CORALean.Global.LinProg.Certify.Theorems.ScaleRowsFeasible

/-!
# What the certificate check guarantees, collected

`LinProg.certify_sound`: every certificate `certify` returns holds, whatever the solver answered.
`LinProg.withBoundRows_feasible`: the bounds written as rows give the program with those bounds;
`LinProg.ofHalfspaces_feasible`: the program of a polytope and a box is that polytope and box.
-/
