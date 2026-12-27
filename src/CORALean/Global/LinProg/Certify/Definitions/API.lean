module

public import CORALean.Global.LinProg.Certify.Definitions.Basic
public import CORALean.Global.LinProg.Certify.Definitions.Feasible
public import CORALean.Global.LinProg.Certify.Definitions.IndexedProgram
public import CORALean.Global.LinProg.Certify.Definitions.IsAffineCertificate
public import CORALean.Global.LinProg.Certify.Definitions.IsCertificate

/-!
# What a program and a certificate mean over ℝ, collected

The real points of a program (`Feasible`), the real value of a cost (`costOf`, in `Basic`), and
what a certificate of one cost claims (`IsCertificate`), or of an affine function of the
variables (`IsAffineCertificate`, `affineValue`).
-/
