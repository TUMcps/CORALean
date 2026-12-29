module

public import CORALean.ContSet.SpectraShadow.Float.Operations.SupportCertified
public import CORALean.ContSet.SpectraShadow.Float.Theorems.DualCertificateOuter
public import CORALean.ContSet.SpectraShadow.Float.Theorems.ImpliedRowsSound
public import CORALean.ContSet.SpectraShadow.Float.Theorems.MemNominalSet
public import CORALean.Global.LinProg.Certify.Theorems.CertifyAffineSound
public import CORALean.Global.LinProg.Certify.Theorems.OfHalfspacesFeasible

@[expose] public section

/-!
# The certified support function of a shadow bounds it

## Inputs
* `S` – spectrahedral shadow
* `H` – the rows of its inequality
* `Y` – the dual matrix for the direction, none to go by the rows
* `d` – direction
* `q` – the certificate

## Hypotheses
* `h` – the certificate is `q`

## Conclusion
* the negated lower bound is at least `dᵀx` on the shadow, and a shadow that is found empty is
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpectraShadow.supportCertified_outer {S : SpectraShadow 𝕋 (Vec 𝕋 n)} {H : HalfspaceRows 𝕋}
    {Y : Option (Array (Array ℚ))} {d : Vec 𝕋 n} {q : LinProgCertificate 𝕋}
    (h : S.supportCertified H Y d = .ok q) : -- --- CONCL ---
    (∀ v, q.lower = some v → ∀ x ∈ InflatedContSet.nominalSet S,
      ∑ i, toReal (d i) * x i ≤ -toReal v) ∧
      (q.empty = true → InflatedContSet.nominalSet S = ∅) := by -- --- PROOF ---
  unfold SpectraShadow.supportCertified at h
  -- by the dual matrix
  cases Y with
  | some Y =>
    obtain rfl : S.dualCertificate Y d = q := by simpa [pure, Except.pure] using h
    exact S.dualCertificate_outer Y d
  | none =>
  -- by the rows
  split_ifs at h with hrows
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
    Bool.not_eq_false] at hrows
  obtain ⟨hrows, hm⟩ := hrows
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  rename_i qs hqs
  have hc := LinProg.certifyAffine_sound _ _ _ _ hqs
  cases qs with
  | nil => simp [throw, throwThe, MonadExceptOf.throw] at h
  | cons p ps =>
    have hq : p.2 = q := by simpa [pure, Except.pure] using h
    have hc := hc p List.mem_cons_self
    -- the direction of the certificate is the one asked for
    have hd : p.1 = Array.ofFn (-d) := by
      unfold LinProg.certifyAffine at hqs
      simp only [bind, Except.bind, pure, Except.pure] at hqs
      split at hqs
      -- one certificate per direction, either way
      · split at hqs
        · simp at hqs
        · rename_i ps' _
          cases ps' <;> simp at hqs
          rw [← hqs.1]
      · split at hqs
        · simp at hqs
        · rename_i ps' _
          cases ps' <;> simp at hqs
          rw [← hqs.1]
    rw [hq, hd] at hc
    obtain ⟨hlow, -, -, hemp⟩ := hc
    -- the variables of a point are feasible
    have hfeas : ∀ x ∈ InflatedContSet.nominalSet S, ∃ β : Fin H.n → ℝ,
        β ∈ (LinProg.ofHalfspaces H #[] #[]).Feasible ∧ ∀ i, x i = toReal (S.c i) +
          ∑ l : Fin H.n, toReal (((Array.ofFn fun i => Array.ofFn fun l => S.G l i).getD i
            #[]).getD l zero) * β l := by
      intro x hx
      obtain ⟨β, hβ, hxβ⟩ := SpectraShadow.mem_nominalSet_iff.mp hx
      obtain ⟨hn, hin, heq⟩ := SpectraShadow.impliedRows_sound hrows hβ
      -- the number of variables of both is one
      obtain ⟨Hn, HA, Hb, HAe, Hbe⟩ := H
      simp only at hn
      subst hn
      refine ⟨β, (LinProg.ofHalfspaces_feasible _ _ _ (Nat.pos_of_ne_zero hm) β).mpr
        ⟨fun i => hin i i.isLt, fun i => heq i i.isLt, fun j => ⟨by simp, by simp⟩⟩, fun i => ?_⟩
      rw [hxβ i]
      simp
    refine ⟨fun v hv x hx => ?_, fun he => ?_⟩
    · obtain ⟨β, hβ, hxβ⟩ := hfeas x hx
      have := hlow v hv β hβ
      have hval : (LinProg.ofHalfspaces H #[] #[]).affineValue
          (Array.ofFn fun i => Array.ofFn fun l => S.G l i) (Array.ofFn S.c)
          (Array.ofFn (-d)) β = -∑ i, toReal (d i) * x i := by
        -- coordinate by coordinate
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
        have hi : (i : ℕ) < n := by simpa using i.isLt
        have := hxβ ⟨i, hi⟩
        simp only [finCongr_apply]
        rw [show Fin.cast (by simp) i = ⟨(i : ℕ), hi⟩ from rfl, this]
        simp [Array.getD, hi, toReal_neg']
        exact Or.inl rfl
      rw [hval] at this
      linarith
    · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨β, hβ, -⟩ := hfeas x hx
      rw [hemp he] at hβ
      exact hβ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
