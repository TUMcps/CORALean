module

public import CORALean.ContSet.Conversion.Float.Operations.HPolytope_to_ConZonotopeBox
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.HPolytope.Float.Theorems.MemToSet
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIff
public import CORALean.ContSet.Interval.Float.Theorems.SubMemResidual
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# CORA's `conZonotope(P)` contains what `P` and the box share

A point `x` of both has box factors `β` with `x = c + diag(r) β` up to the center's error, and each
row a slack factor, since `aᵢ x` lies between its least value over the box and `bᵢ`.

## Inputs
* `P` – polytope in halfspace form
* `B` – box

## Hypotheses
* `hP` – `P` has no slack and no error box

## Conclusion
* every point of `P` in `B` is in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A value within `w` of `0` is a factor times `w`'s coefficient. -/
private theorem HPolytope.aux_factor {w v : ℝ} (h : |v| ≤ |w|) : -- --- CONCL ---
    ∃ t : ℝ, |t| ≤ 1 ∧ w * t = v := by -- --- PROOF ---
  by_cases hw : w = 0
  · subst hw
    exact ⟨0, by simp, by simp_all⟩
  · refine ⟨v / w, ?_, mul_div_cancel₀ v hw⟩
    rw [abs_div, div_le_one (abs_pos.mpr hw)]
    exact h

/-- The row's least value over the box is below its value at every point of the box. -/
private theorem HPolytope.aux_rowLow_le (a : Vec 𝕋 n) (B : Interval (Vec 𝕋 n)) {x : Vec ℝ n}
    (hx : ∀ j, toReal (B.inf j) ≤ x j ∧ x j ≤ toReal (B.sup j)) : -- --- CONCL ---
    toReal (HPolytope.rowLow a B) ≤ ∑ j, toReal (a j) * x j := by -- --- PROOF ---
  refine le_trans (sumDown_le_sum _) (Finset.sum_le_sum fun j _ => ?_)
  rw [toReal_minimum]
  rcases le_total 0 (toReal (a j)) with ha | ha
  · exact le_trans (min_le_left _ _)
      (le_trans (mulDown_le_mul _ _) (mul_le_mul_of_nonneg_left (hx j).1 ha))
  · exact le_trans (min_le_right _ _)
      (le_trans (mulDown_le_mul _ _) (mul_le_mul_of_nonpos_left (hx j).2 ha))

/-- The row's three stored entries and slack hold at the box factors and one slack factor. -/
private theorem HPolytope.aux_rowBox (a r c e : Vec 𝕋 n) (σ b : 𝕋) {x β err : Vec ℝ n}
    (hβ : ∀ j, |β j| ≤ 1) (hx : ∀ j, x j = toReal (c j) + toReal (r j) * β j + err j)
    (he : ∀ j, |err j| ≤ toReal (e j))
    (hσ : toReal σ ≤ ∑ j, toReal (a j) * x j)
    (hb : ∑ j, toReal (a j) * x j ≤ toReal b) : -- --- CONCL ---
    ∃ t : ℝ, |t| ≤ 1 ∧
      |(∑ j, toReal ((HPolytope.rowBox a r c e σ b).1 j) * β j)
          + toReal (HPolytope.rowBox a r c e σ b).2.1 * t
          - toReal (HPolytope.rowBox a r c e σ b).2.2.1|
        ≤ |toReal (HPolytope.rowBox a r c e σ b).2.2.2| := by -- --- PROOF ---
  have half_le : ∀ u : 𝕋, ∀ v : ℝ, toReal u ≤ v → toReal (half u) ≤ v / 2 := fun u v h => by
    rw [toReal_half]; linarith
  have le_half : ∀ u : 𝕋, ∀ v : ℝ, v ≤ toReal u → v / 2 ≤ toReal (half u) := fun u v h => by
    rw [toReal_half]; linarith
  set ax : ℝ := ∑ j, toReal (a j) * x j with hax
  set ac : ℝ := ∑ j, toReal (a j) * toReal (c j) with hac
  set ae : ℝ := ∑ j, toReal (a j) * err j with hae
  -- the slack factor: `a x` lies in `[σ, b]`
  obtain ⟨t, ht, hdt⟩ := HPolytope.aux_factor (w := (toReal σ - toReal b) / 2)
    (v := (toReal b + toReal σ) / 2 - ax) (by
      rw [abs_of_nonpos (show (toReal σ - toReal b) / 2 ≤ 0 by linarith), abs_le]
      constructor <;> linarith)
  refine ⟨t, ht, ?_⟩
  set M : Vec 𝕋 n := (HPolytope.rowBox a r c e σ b).1 with hM
  set d : 𝕋 := (HPolytope.rowBox a r c e σ b).2.1 with hd
  set bv : 𝕋 := (HPolytope.rowBox a r c e σ b).2.2.1 with hbv
  -- the value of the true row
  have hsum : ax = ac + (∑ j, toReal (a j) * toReal (r j) * β j) + ae := by
    rw [hax, hac, hae, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hx j]; ring
  -- what each stored entry is off by
  have hMerr : |∑ j, (toReal (M j) - toReal (a j) * toReal (r j)) * β j|
      ≤ toReal (sumUp fun j => subUp (mulUp (a j) (r j)) (M j)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _))
    have h1 : toReal (M j) ≤ toReal (a j) * toReal (r j) := mulDown_le_mul _ _
    have h2 := mul_le_mulUp (a j) (r j)
    have h3 := sub_le_subUp (mulUp (a j) (r j)) (M j)
    rw [abs_mul, abs_of_nonpos (by linarith)]
    exact le_trans (mul_le_of_le_one_right (by linarith) (hβ j)) (by linarith)
  -- the slack factor's coefficient
  have hDerr : |(toReal d - (toReal σ - toReal b) / 2) * t|
      ≤ toReal (subUp (half (subUp σ b)) d) := by
    have h1 : toReal d ≤ (toReal σ - toReal b) / 2 := half_le _ _ (subDown_le_sub σ b)
    have h2 := le_half _ _ (sub_le_subUp σ b)
    have h3 := sub_le_subUp (half (subUp σ b)) d
    rw [abs_mul, abs_of_nonpos (by linarith)]
    exact le_trans (mul_le_of_le_one_right (by linarith) ht) (by linarith)
  -- the offset
  have hBerr : |(toReal b + toReal σ) / 2 - ac - toReal bv|
      ≤ toReal (subUp (subUp (half (addUp b σ)) (dotDown a c)) bv) := by
    have h1 : toReal bv ≤ (toReal b + toReal σ) / 2 - ac := by
      refine le_trans (subDown_le_sub _ _) (sub_le_sub ?_ (le_dotUp a c))
      exact half_le _ _ (addDown_le_add b σ)
    have h2 : (toReal b + toReal σ) / 2 - ac
        ≤ toReal (subUp (half (addUp b σ)) (dotDown a c)) := by
      refine le_trans (sub_le_sub ?_ (dotDown_le a c)) (sub_le_subUp _ _)
      exact le_half _ _ (add_le_addUp b σ)
    have h3 := sub_le_subUp (subUp (half (addUp b σ)) (dotDown a c)) bv
    rw [abs_of_nonneg (by linarith)]
    linarith
  -- the center's error
  have hCerr : |ae| ≤ toReal (sumUp fun j => mulUp (absolute (a j)) (e j)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _))
    rw [abs_mul, ← toReal_absolute (a j)]
    exact le_trans (mul_le_mul_of_nonneg_left (he j)
      (by rw [toReal_absolute]; exact abs_nonneg _)) (mul_le_mulUp _ _)
  -- the four errors are summed upward
  have hslack : toReal (sumUp fun j => subUp (mulUp (a j) (r j)) (M j))
      + toReal (subUp (half (subUp σ b)) d)
      + toReal (subUp (subUp (half (addUp b σ)) (dotDown a c)) bv)
      + toReal (sumUp fun j => mulUp (absolute (a j)) (e j))
      ≤ toReal (HPolytope.rowBox a r c e σ b).2.2.2 := by
    refine le_trans ?_ (add_le_addUp _ _)
    rw [add_assoc, add_assoc]
    refine add_le_add_right (le_trans ?_ (add_le_addUp _ _)) _
    exact add_le_add_right (add_le_addUp _ _) _
  -- the stored row is the true one plus the four errors
  have hsplit : (∑ j, toReal (M j) * β j) + toReal d * t - toReal bv
      = (∑ j, (toReal (M j) - toReal (a j) * toReal (r j)) * β j)
        + (toReal d - (toReal σ - toReal b) / 2) * t
        + ((toReal b + toReal σ) / 2 - ac - toReal bv) - ae := by
    have h1 : ∑ j, (toReal (M j) - toReal (a j) * toReal (r j)) * β j
        = (∑ j, toReal (M j) * β j) - ∑ j, toReal (a j) * toReal (r j) * β j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    linear_combination hdt - hsum
  rw [hsplit]
  refine le_trans ?_ (le_trans hslack (le_abs_self _))
  refine le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add
    (le_trans (abs_add_le _ _) (add_le_add hMerr hDerr)) hBerr)) hCerr)


-- =======================================  MAIN THEOREM  ======================================= --

theorem HPolytope.conZonotopeBox_contains {P : HPolytope 𝕋 (Vec 𝕋 n)} (hP : P.IsErrFree)
    (B : Interval (Vec 𝕋 n)) : -- --- CONCL ---
    P.toSet ∩ B.toSet ⊆ (P.conZonotopeBox B).toSet := by -- --- PROOF ---
  rintro x ⟨hxP, hxB⟩
  obtain ⟨hle, heq⟩ := (HPolytope.mem_toSet_iff hP).mp hxP
  have hbox : ∀ j, toReal (B.inf j) ≤ x j ∧ x j ≤ toReal (B.sup j) := hxB
  set c := PolyZonotope.midpoint B.inf B.sup with hc
  set r : Vec 𝕋 n := fun j => half (subUp (B.sup j) (B.inf j)) with hr
  set E := PolyZonotope.midpointResidual B.inf B.sup with hE
  set e : Vec 𝕋 n := fun j => addUp (absolute (E.inf j)) (absolute (E.sup j)) with he
  -- the box factors, around the exact center
  set m : Vec ℝ n := fun j => (toReal (B.inf j) + toReal (B.sup j)) / 2 with hm
  have hβ : ∀ j, ∃ t : ℝ, |t| ≤ 1 ∧ toReal (r j) * t = x j - m j := fun j => by
    refine HPolytope.aux_factor (le_trans ?_ (le_abs_self _))
    have h1 := hbox j
    have h2 := sub_le_subUp (B.sup j) (B.inf j)
    rw [hr]
    simp only [hm, toReal_half]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  choose β hβ1 hβx using hβ
  -- x = c + diag(r) β + err
  set err : Vec ℝ n := fun j => m j - toReal (c j) with herr
  have hmE : err ∈ E.toSet := by
    refine Interval.sub_mem_residual fun j => ?_
    have h1 := addDown_le_add (B.inf j) (B.sup j)
    have h2 := add_le_addUp (B.inf j) (B.sup j)
    simp only [hm, toReal_half]
    constructor <;> linarith
  have herre : ∀ j, |err j| ≤ toReal (e j) := fun j => by
    have h1 : toReal (E.inf j) ≤ err j ∧ err j ≤ toReal (E.sup j) := hmE j
    have h2 := add_le_addUp (absolute (E.inf j)) (absolute (E.sup j))
    rw [toReal_absolute, toReal_absolute] at h2
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) h2
    · linarith [neg_abs_le (toReal (E.inf j)), abs_nonneg (toReal (E.sup j)), h1.1]
    · linarith [le_abs_self (toReal (E.sup j)), abs_nonneg (toReal (E.inf j)), h1.2]
  have hx : ∀ j, x j = toReal (c j) + toReal (r j) * β j + err j := fun j => by
    rw [hβx j, herr]; ring
  -- one slack factor per row
  set row := Fin.append
    (fun i => HPolytope.rowBox (P.A i) r c e (HPolytope.rowLow (P.A i) B) (P.b i))
    (fun i => HPolytope.rowBox (P.Ae i) r c e (P.be i) (P.be i)) with hrowdef
  have hrow : ∀ k : Fin (P.m + P.me), ∃ t : ℝ, |t| ≤ 1 ∧
      |(∑ j, toReal ((row k).1 j) * β j) + toReal (row k).2.1 * t - toReal (row k).2.2.1|
      ≤ |toReal (row k).2.2.2| := by
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · simp only [hrowdef, Fin.append_left]
      exact HPolytope.aux_rowBox _ _ _ _ _ _ hβ1 hx herre
        (HPolytope.aux_rowLow_le _ _ hbox) (hle i)
    · simp only [hrowdef, Fin.append_right]
      exact HPolytope.aux_rowBox _ _ _ _ _ _ hβ1 hx herre (le_of_eq (heq i).symm)
        (le_of_eq (heq i))
  choose t ht1 htr using hrow
  -- the nominal point, its factors and the error box
  refine ⟨fun j => x j - err j, ConZonotope.mem_nominalSet_iff.mpr
    ⟨Fin.append β t, ?_, HPolytope.mem_nominal_iff.mpr ⟨fun i => i.elim0, fun k => ?_⟩,
      fun i => ?_⟩, err, hmE, funext fun j => sub_add_cancel _ _⟩
  -- the factors are in the unit box
  · refine Fin.addCases (fun j => ?_) fun k => ?_
    · rw [Fin.append_left]; exact hβ1 j
    · rw [Fin.append_right]; exact ht1 k
  -- the equality rows: box entries, then the one slack entry
  · refine le_of_eq_of_le (congrArg (fun v => |v - _|) ?_) (htr k)
    refine (Fin.sum_univ_add _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr rfl fun j _ => by
        simp only [toRealMat, HPolytope.conZonotopeBox, Fin.append_left]
        rfl
    · refine (Finset.sum_eq_single k (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ k) h).trans
        ?_
      · simp only [toRealMat, HPolytope.conZonotopeBox, Fin.append_right]
        erw [if_neg hl, toReal_zero, zero_mul]
      · simp only [toRealMat, HPolytope.conZonotopeBox, Fin.append_right, if_pos]
        rfl
  -- the generators: only the box factors move the point
  · show x i - err i = toReal (c i) + ∑ j : Fin (n + (P.m + P.me)),
      toReal ((Fin.append (fun (j : Fin n) (i : Fin n) => if i = j then r j else zero)
        (fun _ _ => zero) : Fin (n + (P.m + P.me)) → Vec 𝕋 n) j i) * Fin.append β t j
    rw [Fin.sum_univ_add, Finset.sum_eq_single i]
    · simp only [Fin.append_left, Fin.append_right, if_pos, toReal_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [hx i]; ring
    · intro l _ hl
      simp only [Fin.append_left, if_neg (Ne.symm hl), toReal_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
