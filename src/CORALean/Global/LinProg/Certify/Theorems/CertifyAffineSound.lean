module

public import CORALean.Global.LinProg.Certify.Operations.CertifyAffine
public import CORALean.Global.LinProg.Certify.Theorems.CertifyExactSound

@[expose] public section

/-!
# `LinProg.certifyAffine` proves what it claims

The certificate of each direction holds of `dᵀ(c + Gx)` itself (`affineValue`, read exactly from
the stored entries) over the program's points: `certifyExact_sound` at the exact cost and offset.

## Inputs
* `lp` – the program
* `G` – the matrix
* `c` – the offset vector
* `directions` – the directions
* `qs` – what `certifyAffine` returns

## Hypotheses
* `h` – `certifyAffine` returns `qs`

## Conclusion
* every direction's certificate holds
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


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Without variables the lower bound of the constant program is one of `dᵀc`. -/
private theorem aux_constant_sound (lp : LinProg 𝕋) (hn : lp.n = 0) (G : Array (Array 𝕋))
    (c : Array 𝕋) (directions : List (Array 𝕋))
    {rs : List ((Array 𝕋 × (ℕ → ℚ) × ℚ) × LinProgCertificate 𝕋)}
    (hrs : (step_constantProgram : LinProg 𝕋).certifyExact
      (directions.map fun d => (#[], (fun _ => 0), step_affineOffset c d))
        = .ok rs) : -- --- CONCL ---
    ∀ q ∈ directions.zip (rs.map fun q =>
        (⟨q.2.lower, none, none, false⟩ : LinProgCertificate 𝕋)),
      lp.IsAffineCertificate (lp.affineValue G c q.1) q.2 := by -- --- PROOF ---
  -- the costs of the answers, in order
  have hfst : rs.map (·.1) = directions.map fun d =>
      ((#[] : Array 𝕋), (fun _ : ℕ => (0 : ℚ)), step_affineOffset c d) := by
    unfold certifyExact at hrs
    cases hl : linprogFloat (step_constantProgram : LinProg 𝕋) ((directions.map fun d =>
        ((#[] : Array 𝕋), (fun _ : ℕ => (0 : ℚ)), step_affineOffset c d)).map (·.1)) with
    | error e => rw [hl] at hrs; exact absurd hrs (by simp [bind, Except.bind])
    | ok r =>
      rw [hl] at hrs
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hrs
      rw [← hrs, List.map_map]
      exact List.zipIdx_map_fst 0 _
  -- the pair is the direction and the answer at one position
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  rw [List.length_zip, List.length_map] at hi
  have hir : i < rs.length := by omega
  have hid : i < directions.length := by omega
  have h1 := congrArg (·[i]?) hfst
  simp only [List.getElem?_map, List.getElem?_eq_getElem hir, List.getElem?_eq_getElem hid,
    Option.map_some, Option.some.injEq] at h1
  have hs := certifyExact_sound _ _ hrs _ (List.getElem_mem hir)
  rw [h1] at hs
  simp only [List.getElem_zip, List.getElem_map]
  refine ⟨fun v hv x _ => ?_, fun p hp => (by cases hp), fun u hu => (by cases hu),
    fun he => (by cases he)⟩
  -- the point `0` is feasible for the constant program
  have h0 : (fun _ => 0) ∈ (step_constantProgram : LinProg 𝕋).Feasible := by
    refine ⟨fun k => ?_, fun k => ?_, fun j => ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
    · exact absurd k.isLt (by simp [rowsIneq, step_constantProgram])
    · exact absurd k.isLt (by simp [rowsEq, step_constantProgram])
    · have hj : (j : ℕ) = 0 := Nat.lt_one_iff.mp j.isLt
      simp only [lowerAt, step_constantProgram, hj] at hl
      split at hl
      · cases hl
        simp [SoundFloatArithmetic.toReal_zero]
      · cases hl
    · have hj : (j : ℕ) = 0 := Nat.lt_one_iff.mp j.isLt
      simp only [upperAt, step_constantProgram, hj] at hu
      split at hu
      · cases hu
        simp [SoundFloatArithmetic.toReal_zero]
      · cases hu
  -- the lower bound at that point: without variables the function is `dᵀc`
  have hle := hs.1 v hv _ h0
  haveI : IsEmpty (Fin lp.n) := by rw [hn]; infer_instance
  refine le_trans hle (le_of_eq ?_)
  simp only [affineValue, step_affineOffset, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    mul_zero, Finset.sum_const_zero, Rat.cast_sum, Rat.cast_mul, ToRat.toReal_toRat]


-- =======================================  MAIN THEOREM  ======================================= --

theorem certifyAffine_sound (lp : LinProg 𝕋) (G : Array (Array 𝕋)) (c : Array 𝕋)
    (directions : List (Array 𝕋)) {qs : List (Array 𝕋 × LinProgCertificate 𝕋)}
    (h : lp.certifyAffine G c directions = .ok qs) : -- --- CONCL ---
    ∀ q ∈ qs, lp.IsAffineCertificate (lp.affineValue G c q.1) q.2 := by -- --- PROOF ---
  unfold certifyAffine at h
  split at h
  · rename_i hn
    cases hrs : (step_constantProgram : LinProg 𝕋).certifyExact
        (directions.map fun d => (#[], (fun _ => 0), step_affineOffset c d)) with
    | error e => simp [hrs, bind, Except.bind] at h
    | ok rs =>
      simp only [hrs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact aux_constant_sound lp hn G c directions hrs
  -- the triple of a direction: its hint, exact cost and offset
  set t : Array 𝕋 → Array 𝕋 × (ℕ → ℚ) × ℚ := fun d =>
    (step_hintCost G d c.size lp.n, step_affineCost G d c.size, step_affineOffset c d) with ht
  -- what `certifyExact` returned for them
  cases hrs : lp.certifyExact (directions.map t) with
  | error e => simp [hrs, bind, Except.bind] at h
  | ok rs =>
    simp only [hrs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    -- its costs are the triples, in order
    have hfst : rs.map (·.1) = directions.map t := by
      unfold certifyExact at hrs
      cases hl : linprogFloat lp ((directions.map t).map (·.1)) with
      | error e => rw [hl] at hrs; exact absurd hrs (by simp [bind, Except.bind])
      | ok r =>
        rw [hl] at hrs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hrs
        rw [← hrs, List.map_map]
        exact List.zipIdx_map_fst 0 _
    intro q hq
    -- the pair is the direction and the certificate at one position
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_zip, List.length_map] at hi
    have hir : i < rs.length := by omega
    have hid : i < directions.length := by omega
    have h1 := congrArg (·[i]?) hfst
    simp only [List.getElem?_map, List.getElem?_eq_getElem hir, List.getElem?_eq_getElem hid,
      Option.map_some, Option.some.injEq] at h1
    have hs := certifyExact_sound lp _ hrs _ (List.getElem_mem hir)
    rw [h1] at hs
    simp only [List.getElem_zip, List.getElem_map]
    -- the exact cost and offset are the map's value
    have hF : (fun x : Fin lp.n → ℝ => (step_affineOffset c directions[i] : ℝ)
        + ∑ j : Fin lp.n, (step_affineCost G directions[i] c.size j : ℝ) * x j)
        = lp.affineValue G c directions[i] := by
      funext x
      simp only [step_affineOffset, step_affineCost, affineValue, Rat.cast_sum, Rat.cast_mul,
        ToRat.toReal_toRat, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      rw [Finset.sum_comm]
    rw [hF] at hs
    exact hs

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
