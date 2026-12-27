module

public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_TaylmCora
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Taylm.Float.Theorems.ConstSparseOuter
public import CORALean.ContSet.Taylm.Float.Theorems.PlusMergedOuter
public import CORALean.ContSet.Taylm.Float.Theorems.PowBinaryOuter
public import CORALean.ContSet.Taylm.Float.Theorems.ScaleOuter
public import CORALean.ContSet.Taylm.Float.Theorems.TimesMergedOuter
public import CORALean.ContSet.Taylm.Real.Theorems.Basic
public import CORALean.ContSet.Taylm.Real.Theorems.MonomialSingle

@[expose] public section

/-!
# CORA.cpp's Taylor models of a polynomial zonotope hold it

Every operation of the conversion encloses what it stands for: the variable `1 · aⱼ`, its powers,
the products of a monomial, the scaled monomials and their sums. So the model of coordinate `i`
encloses `cᵢ + Σₗ Gₗᵢ aᴱₗ + Σⱼ GIⱼᵢ βⱼ`, and with the error box joined the models hold the set.

## Inputs
* `N` – the order of the models
* `pZ` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* the set lies in the set of its Taylor models
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The variable `j` as a model. -/
private theorem PolyZonotope.aux_variable_encloses {k : ℕ} (N : ℕ) (j : Fin k) :
    (⟨[((one : 𝕋), Pi.single j 1)], ⟨zero, zero⟩, ⟨zero, zero⟩, N⟩ : Taylm 𝕋 k).Encloses
      fun t => t j := by
  intro t _
  simp [Taylm.inflated, Real.Taylm.poly, Real.Taylm.polyOf, Real.Taylm.monomial_single,
    toReal_zero, toReal_one]

/-- A sum of scaled models, added left to right to a first one. -/
private theorem PolyZonotope.aux_sum_encloses {k : ℕ} {ι : Type} (l : List ι) (M : ι → Taylm 𝕋 k)
    (s : ι → 𝕋) (g : ι → Vec ℝ k → ℝ) (hM : ∀ j, (M j).Encloses (g j)) : -- --- CONCL ---
    ∀ {T : Taylm 𝕋 k} {f : Vec ℝ k → ℝ}, T.Encloses f →
      (l.foldl (fun t j => t.plusMerged ((M j).scale (s j))) T).Encloses
        fun t => f t + (l.map fun j => g j t * toReal (s j)).sum := by -- --- PROOF ---
  induction l with
  | nil => intro T f h; simpa using h
  | cons j l ih =>
    intro T f h
    have := ih (Taylm.plusMerged_outer h (Taylm.scale_outer (hM j) (s j)))
    simpa [add_assoc] using this

/-- The monomial of a generator, factor by factor. -/
private theorem PolyZonotope.aux_monomial_encloses {k p : ℕ} (N : ℕ) (E : Fin p → ℕ)
    (a : Fin p → Taylm 𝕋 k) (v : Fin p → Fin k) (ha : ∀ j, (a j).Encloses fun t => t (v j))
    (l : List (Fin p)) : -- --- CONCL ---
    ∀ {T : Taylm 𝕋 k} {f : Vec ℝ k → ℝ}, T.Encloses f →
      (l.foldl (fun t j => if 0 < E j then Taylm.timesMerged N t ((a j).powBinary (E j)) else t)
        T).Encloses fun t => f t * (l.map fun j => t (v j) ^ E j).prod := by -- --- PROOF ---
  induction l with
  | nil => intro T f h; simpa using h
  | cons j l ih =>
    intro T f h
    rw [List.foldl_cons]
    split_ifs with hE
    · have := ih (Taylm.timesMerged_outer N h (Taylm.powBinary_outer (ha j) (E j)))
      simpa [mul_assoc] using this
    · have h0 : E j = 0 := by omega
      have := ih h
      simpa [h0] using this


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.taylmCora_contains (N : ℕ) (pZ : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    pZ.toSet ⊆ Taylm.toSet (pZ.taylmCora N) := by -- --- PROOF ---
  rintro _ ⟨z, hz, e, he, rfl⟩
  obtain ⟨a, β, ha, hβ, hz⟩ := PolyZonotope.mem_nominalSet_iff.mp hz
  have ht : ∀ k, |Fin.append a β k| ≤ 1 := fun k =>
    Fin.addCases (fun k => by simpa using ha k) (fun l => by simpa using hβ l) k
  refine ⟨Fin.append a β, ht, fun i => ?_⟩
  -- the variables and the monomials of the definition
  set v : Fin (pZ.p + pZ.q) → Taylm 𝕋 (pZ.p + pZ.q) := fun j =>
    ⟨[(one, Pi.single j 1)], ⟨zero, zero⟩, ⟨zero, zero⟩, N⟩ with hv
  set mono : Fin pZ.h → Taylm 𝕋 (pZ.p + pZ.q) := fun l => (List.finRange pZ.p).foldl (fun t k =>
      if 0 < pZ.E k l then Taylm.timesMerged N t ((v (Fin.castAdd pZ.q k)).powBinary (pZ.E k l))
      else t) (Taylm.constSparse (pZ.p + pZ.q) one N) with hmono
  have hmonoE : ∀ l, (mono l).Encloses fun t =>
      Real.PolyZonotope.monomial pZ.E (fun k => t (Fin.castAdd pZ.q k)) l := by
    intro l
    have h := PolyZonotope.aux_monomial_encloses N (fun k => pZ.E k l)
      (fun k => v (Fin.castAdd pZ.q k)) (fun k => Fin.castAdd pZ.q k)
      (fun k => PolyZonotope.aux_variable_encloses N _) (List.finRange pZ.p)
      (Taylm.constSparse_outer (pZ.p + pZ.q) (one : 𝕋) N).1
    simpa [toReal_one, Real.PolyZonotope.monomial, List.prod_ofFn, ← List.ofFn_eq_map] using h
  -- the model of coordinate `i` before its error box, on the point of the coefficients
  set T := (List.finRange pZ.q).foldl
    (fun t j => t.plusMerged ((v (Fin.natAdd pZ.p j)).scale (pZ.GI j i)))
    ((List.finRange pZ.h).foldl (fun t l => t.plusMerged ((mono l).scale (pZ.G l i)))
      (Taylm.constSparse (pZ.p + pZ.q) (pZ.c i) N)) with hT
  have hTE := PolyZonotope.aux_sum_encloses (List.finRange pZ.q) (fun j => v (Fin.natAdd pZ.p j))
    (fun j => pZ.GI j i) (fun j t => t (Fin.natAdd pZ.p j))
    (fun j => PolyZonotope.aux_variable_encloses N _)
    (PolyZonotope.aux_sum_encloses (List.finRange pZ.h) mono (fun l => pZ.G l i) _ hmonoE
      (Taylm.constSparse_outer (pZ.p + pZ.q) (pZ.c i) N).1) (Fin.append a β) ht
  -- the model of the definition is `T` with the error box joined
  have hdef : pZ.taylmCora N i = { T with
      I_error := ⟨addDown T.I_error.inf (pZ.I_error.inf i),
        addUp T.I_error.sup (pZ.I_error.sup i)⟩ } := by
    have hget : ∀ {α : Type} {m : ℕ} (f : Fin m → α) (l : Fin m) (d : α),
        (Array.ofFn f).getD l.val d = f l := fun f l d => by simp [Array.getD]
    simp only [PolyZonotope.taylmCora, hget, hT, hmono, hv]
  -- the point of the set is the value that `T` encloses
  have hzi : z i = toReal (pZ.c i)
      + ((List.finRange pZ.h).map fun l => Real.PolyZonotope.monomial pZ.E
          (fun k => Fin.append a β (Fin.castAdd pZ.q k)) l * toReal (pZ.G l i)).sum
      + ((List.finRange pZ.q).map fun j =>
          Fin.append a β (Fin.natAdd pZ.p j) * toReal (pZ.GI j i)).sum := by
    rw [hz i, ← List.ofFn_eq_map, ← List.ofFn_eq_map, List.sum_ofFn, List.sum_ofFn]
    simp only [Fin.append_left, Fin.append_right, mul_comm]
  have he' : toReal (pZ.I_error.inf i) ≤ e i ∧ e i ≤ toReal (pZ.I_error.sup i) := he i
  have h1 := addDown_le_add T.I_error.inf (pZ.I_error.inf i)
  have h2 := add_le_addUp T.I_error.sup (pZ.I_error.sup i)
  beta_reduce at hTE
  rw [← hzi] at hTE
  show (pZ.taylmCora N i).inflated.rem.inf ≤ z i + e i -
    (pZ.taylmCora N i).inflated.poly (Fin.append a β) ∧ z i + e i -
    (pZ.taylmCora N i).inflated.poly (Fin.append a β) ≤ (pZ.taylmCora N i).inflated.rem.sup
  rw [hdef]
  simp only [Taylm.inflated, Real.Taylm.poly] at hTE ⊢
  constructor <;> linarith [hTE.1, hTE.2, he'.1, he'.2]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
