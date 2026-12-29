module

public import CORALean.Global.LinProg.Certify.Theorems.CertifyAffineSound
public import CORALean.Global.LinProg.Certify.Theorems.CertifyExactRounded
public import CORALean.Global.LinProg.Certify.Theorems.CertifyExactSound
public import CORALean.Global.LinProg.Certify.Theorems.CertifySound
public import CORALean.Global.LinProg.Certify.Theorems.ContainedCertifiedSubset
public import CORALean.Global.LinProg.Certify.Theorems.ContainedCertifiedWithin
public import CORALean.Global.LinProg.Certify.Theorems.EqualCertifiedExact
public import CORALean.Global.LinProg.Certify.Theorems.EqualCertifiedWithin
public import CORALean.Global.LinProg.Certify.Theorems.ExtremePointsCertifiedExact
public import CORALean.Global.LinProg.Certify.Theorems.FactorCheckIff
public import CORALean.Global.LinProg.Certify.Theorems.HeldCertifiedNear
public import CORALean.Global.LinProg.Certify.Theorems.HostContainsCertifiedNear
public import CORALean.Global.LinProg.Certify.Theorems.HostContainsCertifiedSound
public import CORALean.Global.LinProg.Certify.Theorems.HostIsFullDimBundleCertifiedSound
public import CORALean.Global.LinProg.Certify.Theorems.HostIsFullDimCertifiedSound
public import CORALean.Global.LinProg.Certify.Theorems.HullWeightsSound
public import CORALean.Global.LinProg.Certify.Theorems.InHullCertifiedSound
public import CORALean.Global.LinProg.Certify.Theorems.InteriorCertifiedSound
public import CORALean.Global.LinProg.Certify.Theorems.KeepRowsCertifiedExact
public import CORALean.Global.LinProg.Certify.Theorems.MemberCertifiedSound
public import CORALean.Global.LinProg.Certify.Theorems.NegativeDirectionEqNone
public import CORALean.Global.LinProg.Certify.Theorems.OfHalfspacesFeasible
public import CORALean.Global.LinProg.Certify.Theorems.PointsCertifiedNear
public import CORALean.Global.LinProg.Certify.Theorems.RatBelowLe
public import CORALean.Global.LinProg.Certify.Theorems.RefutesBoxSound
public import CORALean.Global.LinProg.Certify.Theorems.RowFollowsSound
public import CORALean.Global.LinProg.Certify.Theorems.RowSizeEqNorm
public import CORALean.Global.LinProg.Certify.Theorems.RowsPointsCertifiedWithin
public import CORALean.Global.LinProg.Certify.Theorems.ScaleRowsFeasible
public import CORALean.Global.LinProg.Certify.Theorems.SolveIndexedCertifyEncloses
public import CORALean.Global.LinProg.Certify.Theorems.WithBoundRowsFeasible

/-!
# What the certificate check guarantees, collected

`LinProg.certify_sound`: every certificate `certify` returns holds, whatever the solver answered.
`LinProg.withBoundRows_feasible`: the bounds written as rows give the program with those bounds;
`LinProg.ofHalfspaces_feasible`: the program of a polytope and a box is that polytope and box.
-/
