module

public import CORALean.ContSet.ZonoBundle.Float.Operations.DisjointExact
public import CORALean.ContSet.Zonotope.Real.Theorems.MemToSet
public import CORALean.Global.LinProg.Certify.Theorems.CertifyExactSound
public import CORALean.Global.LinProg.Certify.Theorems.WithBoundRowsFeasible

@[expose] public section

/-!
# `ZonoBundle.disjointExact` is sound

A common point `x` of the members gives a point of the program: `x`, and per member the factors and
the error that write `x` in it. So where the certificate check proves the program empty
(`certifyExact_sound`), the bundle is empty.

## Inputs
* `zB` – bundle

## Hypotheses
* `h` – the check answers `true`

## Conclusion
* the bundle holds no point
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Pointwise

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A common point of the members is a point of the program. -/
private theorem aux_feasible (zB : ZonoBundle (Vec 𝕋 n)) {x : Vec ℝ n}
    (hx : ∀ i, x ∈ (zB.Z i).toSet) (hn : 0 < n) : -- --- CONCL ---
    (ZonoBundle.step_program zB).Feasible.Nonempty := by -- --- PROOF ---
  -- per member, the factors and the error that write `x`
  have h : ∀ i, ∃ β : Fin (zB.Z i).h → ℝ, (∀ j, |β j| ≤ 1) ∧ ∃ e : Vec ℝ n,
      e ∈ (zB.Z i).I_error.toSet ∧ ∀ r, x r = toReal ((zB.Z i).c r)
        + ∑ j, toReal ((zB.Z i).G j r) * β j + e r := fun i => by
    obtain ⟨y, hy, e, he, rfl⟩ := Set.mem_add.mp (hx i)
    obtain ⟨β, hβ, hyβ⟩ := Real.Zonotope.mem_toSet_iff.mp hy
    exact ⟨β, hβ, e, he, fun r => congrArg (· + e r) (hyβ r)⟩
  choose β hβ e he heq using h
  -- the values of the variables, in the program's numbering
  let w : ZonoBundle.step_Var zB → ℝ := Sum.elim x fun v => Sum.elim (β v.1) (e v.1) v.2
  let z : Fin (ZonoBundle.step_size zB) → ℝ := fun v => w ((ZonoBundle.step_index zB).symm v)
  have hN : 0 < (ZonoBundle.step_rows zB).n := Nat.add_pos_left hn _
  refine ⟨z, (LinProg.withBoundRows_feasible (ZonoBundle.step_rows zB) _ _ hN z).mpr
    ⟨fun a => absurd a.isLt (by simp [LinProg.rowsIneq, ZonoBundle.step_rows]),
      fun a => ?_, fun v => ?_⟩⟩
  -- the equality rows: row `a` belongs to one member and coordinate
  · have ha : (a : ℕ) < zB.k * n := by
      have := a.isLt
      simp only [LinProg.rowsEq, ZonoBundle.step_rows, Array.size_ofFn] at this
      split at this <;> omega
    set p := finProdFinEquiv.symm (⟨a, ha⟩ : Fin (zB.k * n)) with hp
    -- the row's coefficients, read back from the flat array
    have hcoeff : ∀ v : Fin (ZonoBundle.step_size zB), (ZonoBundle.step_rows zB).eqAt a v
        = ZonoBundle.step_coeff zB p.1 p.2 ((ZonoBundle.step_index zB).symm v) := fun v => by
      have hlt : (a : ℕ) * ZonoBundle.step_size zB + v < zB.k * n * ZonoBundle.step_size zB := by
        have := Nat.mul_le_mul_right (ZonoBundle.step_size zB) (Nat.succ_le_of_lt ha)
        rw [Nat.succ_mul] at this
        omega
      have hq : finProdFinEquiv.symm (⟨_, hlt⟩ : Fin (zB.k * n * ZonoBundle.step_size zB))
          = (⟨a, ha⟩, v) := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
      simp only [LinProg.eqAt, ZonoBundle.step_rows, Array.getD_eq_getD_getElem?,
        Array.getElem?_ofFn, hlt, dif_pos, Option.getD_some, hq, ← hp]
    have hb : (ZonoBundle.step_rows zB).beq.getD a zero = (zB.Z p.1).c p.2 := by
      simp only [ZonoBundle.step_rows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, ha,
        dif_pos, Option.getD_some, ← hp]
    rw [hb]
    simp only [hcoeff]
    -- the sum over the numbering is the sum over the variables
    show ∑ v : Fin (ZonoBundle.step_size zB), toReal (ZonoBundle.step_coeff zB p.1 p.2
      ((ZonoBundle.step_index zB).symm v)) * z v = toReal ((zB.Z p.1).c p.2)
    rw [← Equiv.sum_comp (ZonoBundle.step_index zB)]
    simp only [z, Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    -- the point's own columns give `x r`
    have hpt : ∑ s : Fin n, toReal (ZonoBundle.step_coeff zB p.1 p.2 (.inl s)) * w (.inl s)
        = x p.2 := by
      rw [Finset.sum_eq_single p.2]
      · simp [ZonoBundle.step_coeff, toReal_one, w]
      · intro s _ hs; simp [ZonoBundle.step_coeff, hs, toReal_zero]
      · simp
    -- only the row's member has nonzero coefficients among the blocks
    have hblock : ∑ i : Fin zB.k, ∑ v : Fin (zB.Z i).h ⊕ Fin n,
          toReal (ZonoBundle.step_coeff zB p.1 p.2 (.inr ⟨i, v⟩)) * w (.inr ⟨i, v⟩)
        = -(∑ j, toReal ((zB.Z p.1).G j p.2) * β p.1 j) - e p.1 p.2 := by
      rw [Finset.sum_eq_single p.1]
      · rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by
            simp [ZonoBundle.step_coeff, toReal_neg, w]
        · rw [Finset.sum_eq_single p.2]
          · simp [ZonoBundle.step_coeff, toReal_neg, toReal_one, w]
          · intro s _ hs; simp [ZonoBundle.step_coeff, hs, toReal_zero]
          · simp
      · intro i _ hi
        exact Finset.sum_eq_zero fun v _ => by
          cases v <;> simp [ZonoBundle.step_coeff, hi, toReal_zero]
      · simp
    rw [hpt, hblock, heq p.1 p.2]
    ring
  -- the bounds: the point is free, a factor in `[-1, 1]`, an error in its box
  · change Fin (ZonoBundle.step_size zB) at v
    obtain ⟨u, rfl⟩ := (ZonoBundle.step_index zB).surjective v
    have hu : z (ZonoBundle.step_index zB u) = w u := by simp only [z, Equiv.symm_apply_apply]
    -- the stored bound of a variable is its own
    have hget : ∀ (f : ZonoBundle.step_Var zB → Option 𝕋), (Array.ofFn fun v =>
        f ((ZonoBundle.step_index zB).symm v)).getD (ZonoBundle.step_index zB u) none = f u :=
      fun f => by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
        erw [dif_pos (ZonoBundle.step_index zB u).isLt]
        simp only [Option.getD_some, Fin.eta, Equiv.symm_apply_apply]
    erw [hget, hget, hu]
    rcases u with s | ⟨i, j | s⟩
    · exact ⟨fun l hl => absurd hl (by simp [ZonoBundle.step_lower]),
        fun l hl => absurd hl (by simp [ZonoBundle.step_upper])⟩
    · refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · obtain rfl := Option.some.inj hl
        simpa [w, toReal_neg, toReal_one] using (abs_le.mp (hβ i j)).1
      · obtain rfl := Option.some.inj hl
        simpa [w, toReal_one] using (abs_le.mp (hβ i j)).2
    · refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · obtain rfl := Option.some.inj hl
        exact (he i s).1
      · obtain rfl := Option.some.inj hl
        exact (he i s).2


-- =======================================  MAIN THEOREM  ======================================= --

/-- Where the check answers `true`, the bundle holds no point. -/
theorem ZonoBundle.disjointExact_sound {zB : ZonoBundle (Vec 𝕋 n)}
    (h : zB.disjointExact = true) : -- --- CONCL ---
    zB.toSet = (∅ : Set (Vec ℝ n)) := by -- --- PROOF ---
  unfold ZonoBundle.disjointExact at h
  dsimp only at h
  split_ifs at h with hn
  -- the check's one certificate, which proves emptiness
  split at h
  case h_2 => simp at h
  case h_1 q hq =>
    have hs := LinProg.certifyExact_sound _ _ hq q (List.mem_singleton_self q)
    have hF := hs.2.2.2 h
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hm : ∀ i, x ∈ (zB.Z i).toSet := fun i =>
      Set.mem_iInter₂.mp hx _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact (aux_feasible zB hm hn).ne_empty hF

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
