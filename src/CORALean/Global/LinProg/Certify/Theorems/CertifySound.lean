module

public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.Certify.Definitions.IsCertificate
public import CORALean.Global.LinProg.Certify.Theorems.CertifyExactSound

@[expose] public section

/-!
# `LinProg.certify` proves what it claims

Every certificate `certify` returns holds (`IsCertificate`), whatever the solver answered:
`certifyExact_sound` at the costs read exactly, without offset.

## Inputs
* `lp` – the program
* `costs` – the costs
* `qs` – what `certify` returns

## Hypotheses
* `h` – `certify` returns `qs`

## Conclusion
* every cost's certificate holds
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =======================================  MAIN THEOREM  ======================================= --

theorem certify_sound (lp : LinProg 𝕋) (costs : List (Array 𝕋))
    {qs : List (Array 𝕋 × LinProgCertificate 𝕋)}
    (h : lp.certify costs = .ok qs) : -- --- CONCL ---
    ∀ q ∈ qs, lp.IsCertificate q.1 q.2 := by -- --- PROOF ---
  unfold certify at h
  cases hrs : lp.certifyExact
      (costs.map fun c => (c, (fun j => ToRat.toRat (c.getD j zero)), 0)) with
  | error e =>
    rw [hrs] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok rs =>
    simp only [hrs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hs := certifyExact_sound lp _ hrs p hp
    -- the returned cost is one of the costs, read exactly
    have hc : p.1.2.1 = (fun j => ToRat.toRat (p.1.1.getD j zero)) ∧ p.1.2.2 = 0 := by
      unfold certifyExact at hrs
      cases hl : linprogFloat lp ((costs.map fun c =>
          (c, (fun j => ToRat.toRat (c.getD j zero)), (0 : ℚ))).map (·.1)) with
      | error e => rw [hl] at hrs; exact absurd hrs (by simp [bind, Except.bind])
      | ok r =>
        rw [hl] at hrs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hrs
        rw [← hrs] at hp
        obtain ⟨⟨a, k⟩, hm, rfl⟩ := List.mem_map.mp hp
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hm)
        exact ⟨rfl, rfl⟩
    have hF : (fun x : Fin lp.n → ℝ => (p.1.2.2 : ℝ) + ∑ j : Fin lp.n, (p.1.2.1 j : ℝ) * x j)
        = costOf p.1.1 := by
      funext x
      simp only [hc.1, hc.2, costOf, Rat.cast_zero, zero_add, ToRat.toReal_toRat]
    rw [hF] at hs
    exact hs

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
