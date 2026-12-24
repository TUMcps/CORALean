module

public import CORALean.ContSet.Zonotope.Float.Operations.CubMap
public import CORALean.ContSet.Zonotope.Float.Theorems.CubFoldBracket

@[expose] public section

/-!
# The coefficient of a monomial of `cubMap` lies between its two roundings

`Zonotope.step_cubMapMonomial` on the stored columns brackets `Real.Zonotope.cubFold` on the
read-back operand: first the entries of `Zᵀ T{i,k} Z` folded onto the upper triangle, then their
sum over `k` weighted with a column, then the up to three orders of the monomial.

## Inputs
* `T` – cubic tensor
* `Z` – zonotope
* `i` – output coordinate
* `x` – first column of the monomial
* `y` – second column
* `w` – third column

## Hypotheses
* none

## Conclusion
* exact coefficient lies between the two roundings
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m N : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The folded entry is between its two roundings. -/
private theorem Zonotope.aux_folded_bracket (T : Fin n → Mat 𝕋 n n) (z : Fin N → Vec 𝕋 n)
    (k : Fin n) (a b : Fin N) : -- --- CONCL ---
    let quad : ℝ := if a < b then
        toRealVec (z a) ⬝ᵥ (toRealMat (T k) *ᵥ toRealVec (z b))
          + toRealVec (z b) ⬝ᵥ (toRealMat (T k) *ᵥ toRealVec (z a))
      else if a = b then toRealVec (z a) ⬝ᵥ (toRealMat (T k) *ᵥ toRealVec (z a)) else 0
    toReal (Zonotope.step_cubMapFolded T z)[k][a][b].1 ≤ quad
      ∧ quad ≤ toReal (Zonotope.step_cubMapFolded T z)[k][a][b].2 := by -- --- PROOF ---
  intro quad
  -- an entry of `Zᵀ T Z`
  have h : ∀ a b, toReal (PolyZonotope.quadDown (z b) (mulVecDown (fun r j => T k j r) (z a))
          (mulVecUp (fun r j => T k j r) (z a)))
        ≤ toRealVec (z a) ⬝ᵥ (toRealMat (T k) *ᵥ toRealVec (z b))
      ∧ toRealVec (z a) ⬝ᵥ (toRealMat (T k) *ᵥ toRealVec (z b))
        ≤ toReal (PolyZonotope.quadUp (z b) (mulVecDown (fun r j => T k j r) (z a))
          (mulVecUp (fun r j => T k j r) (z a))) := by
    intro a b
    have hw : ∀ r, toReal (mulVecDown (fun r j => T k j r) (z a) r)
          ≤ (toRealMat (fun r j => T k j r) *ᵥ toRealVec (z a)) r
        ∧ (toRealMat (fun r j => T k j r) *ᵥ toRealVec (z a)) r
          ≤ toReal (mulVecUp (fun r j => T k j r) (z a) r) :=
      fun r => ⟨dotDown_le (fun j => T k j r) (z a), le_dotUp (fun j => T k j r) (z a)⟩
    have hT : toRealVec (z b) ⬝ᵥ (toRealMat (fun r j => T k j r) *ᵥ toRealVec (z a))
        = toRealVec (z a) ⬝ᵥ (toRealMat (T k) *ᵥ toRealVec (z b)) := by
      have : toRealMat (fun r j => T k j r) = (toRealMat (T k))ᵀ := rfl
      rw [this, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [← hT]
    exact ⟨PolyZonotope.quadDown_le (g := z b) hw, PolyZonotope.le_quadUp (g := z b) hw⟩
  -- the upper entry and its transpose, a square, or `0`
  simp only [quad, Zonotope.step_cubMapFolded, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  split_ifs with h1 h2
  · exact ⟨le_trans (addDown_le_add _ _) (add_le_add (h a b).1 (h b a).1),
      le_trans (add_le_add (h a b).2 (h b a).2) (add_le_addUp _ _)⟩
  · exact h a a
  · simp [toReal_zero]

/-- An entry of `listQuad{j}` is between its two roundings. -/
private theorem Zonotope.aux_listQuad_bracket (T : Fin n → Mat 𝕋 n n) (z : Fin N → Vec 𝕋 n)
    (j a b : Fin N) : -- --- CONCL ---
    let quad : Fin n → ℝ := fun k => if a < b then
        toRealVec (z a) ⬝ᵥ (toRealMat (T k) *ᵥ toRealVec (z b))
          + toRealVec (z b) ⬝ᵥ (toRealMat (T k) *ᵥ toRealVec (z a))
      else if a = b then toRealVec (z a) ⬝ᵥ (toRealMat (T k) *ᵥ toRealVec (z a)) else 0
    toReal (Zonotope.step_cubMapListQuad T z)[j][a][b].1 ≤ ∑ k, quad k * toRealVec (z j) k
      ∧ ∑ k, quad k * toRealVec (z j) k
        ≤ toReal (Zonotope.step_cubMapListQuad T z)[j][a][b].2 := by -- --- PROOF ---
  intro quad
  -- the sum over `k` in reversed order
  have hs : ∑ k, quad k * toRealVec (z j) k
      = toRealVec (fun k => z j k.rev) ⬝ᵥ fun k => quad k.rev := by
    rw [dotProduct, ← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hw := fun k : Fin n => Zonotope.aux_folded_bracket T z k.rev a b
  rw [hs]
  simp only [Zonotope.step_cubMapListQuad, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  exact ⟨PolyZonotope.quadDown_le (g := fun k => z j k.rev) hw,
    PolyZonotope.le_quadUp (g := fun k => z j k.rev) hw⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- The coefficient of a monomial is between its two roundings. -/
theorem Zonotope.cubMapMonomial_bracket (T : Fin m → Fin n → Mat 𝕋 n n)
    (Z : Zonotope (Vec 𝕋 n)) (i : Fin m) (x y w : Fin (Z.h + 1)) : -- --- CONCL ---
    let W := Zonotope.step_cubMapListQuad (T i) (Fin.cons Z.c Z.G : Fin (Z.h + 1) → Vec 𝕋 n)
    let r := Real.Zonotope.cubFold (fun i k => toRealMat (T i k))
      (nominal Z : Real.Zonotope (Vec ℝ n)) i x y w
    toReal (Zonotope.step_cubMapMonomial W x y w).1 ≤ r
      ∧ r ≤ toReal (Zonotope.step_cubMapMonomial W x y w).2 := by -- --- PROOF ---
  intro W r
  -- the extended columns, read back
  have hext : (Fin.cons (nominal Z : Real.Zonotope (Vec ℝ n)).c
        (nominal Z : Real.Zonotope (Vec ℝ n)).G : Fin (Z.h + 1) → Vec ℝ n)
      = fun j => toRealVec ((Fin.cons Z.c Z.G : Fin (Z.h + 1) → Vec 𝕋 n) j) := by
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    simp only [Fin.cons_succ]
    rfl
  have hB := Zonotope.aux_listQuad_bracket (T i) (Fin.cons Z.c Z.G : Fin (Z.h + 1) → Vec 𝕋 n)
  simp only [r, Real.Zonotope.cubFold, hext, Zonotope.step_cubMapMonomial]
  -- the two other orders, present or `0`
  set A := (if x < y ∧ y < w then W[y][x][w] else (zero, zero) : 𝕋 × 𝕋) with hA
  set B := (if x < w then W[w][x][y] else (zero, zero) : 𝕋 × 𝕋) with hB'
  rw [add_right_comm]
  refine ⟨le_trans (addDown_le_add _ _) (add_le_add (le_trans (addDown_le_add _ _)
      (add_le_add (hB x y w).1 ?_)) ?_),
    le_trans (add_le_add (le_trans (add_le_add (hB x y w).2 ?_) (add_le_addUp _ _)) ?_)
      (add_le_addUp _ _)⟩
  · rw [hA]
    by_cases hc : x < y ∧ y < w
    · rw [if_pos hc, if_pos hc]; exact (hB y x w).1
    · rw [if_neg hc, if_neg hc]; exact toReal_zero.le
  · rw [hB']
    by_cases hc : x < w
    · rw [if_pos hc, if_pos hc]; exact (hB w x y).1
    · rw [if_neg hc, if_neg hc]; exact toReal_zero.le
  -- the same from above
  · rw [hA]
    by_cases hc : x < y ∧ y < w
    · rw [if_pos hc, if_pos hc]; exact (hB y x w).2
    · rw [if_neg hc, if_neg hc]; exact toReal_zero.ge
  · rw [hB']
    by_cases hc : x < w
    · rw [if_pos hc, if_pos hc]; exact (hB w x y).2
    · rw [if_neg hc, if_neg hc]; exact toReal_zero.ge

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
