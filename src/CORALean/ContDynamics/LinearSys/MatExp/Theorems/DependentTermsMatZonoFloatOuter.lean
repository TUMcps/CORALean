module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.DependentTermsMatZonoFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.DependentTermsMatZonoOuter
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# The dependent terms that run enclose the square and the second order sum

At `ℝ`, the two matrix zonotopes of `MatExp.dependentTermsMatZonoFloat` are those of
`MatExp.dependentTermsMatZono` with the generators of the pairs listed row by row, so they hold
`r² M²` and `I + M r + ½ M² r²` of every member `M`.

## Inputs
* `Z` – matrix zonotope
* `r` – time step
* `M` – matrix

## Hypotheses
* `hM` – the matrix is a member of `Z`

## Conclusion
* the two terms lie in the two zonotopes
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps
open CORALean.Real

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A zonotope whose generators are those of `Z` in another order holds the members of `Z`. -/
private theorem MatExp.aux_reordered (Z : Zonotope (Mat ℝ n n)) {l : ℕ} (e : Fin l ≃ Fin Z.h)
    (c : Mat ℝ n n) (G : Fin l → Mat ℝ n n) (center : c = Z.c) (gens : ∀ k, G k = Z.G (e k))
    {x : Mat ℝ n n} (hx : x ∈ Z.toSet) : -- --- CONCL ---
    x ∈ (⟨l, c, G⟩ : Zonotope (Mat ℝ n n)).toSet := by -- --- PROOF ---
  obtain ⟨β, hβ, rfl⟩ := hx
  refine ⟨fun k => β (e k), fun k => hβ (e k), ?_⟩
  rw [center]
  refine congrArg (Z.c + ·) (Eq.symm ?_)
  exact Fintype.sum_equiv e _ _ fun k => by simp only [gens]

/-- The product that runs is the product of matrices. -/
private theorem MatExp.aux_mul (A B : Mat ℝ n n) :
    MatExp.step_mulDep (𝕋 := ℝ) A B = A * B := by
  funext i j
  rw [Matrix.mul_apply, Fin.sum_univ_def, List.sum_eq_foldr, List.foldr_map]
  rfl

/-- The listed pairs are those of `dependentTerms`, each once. -/
private theorem MatExp.aux_pairs (h : ℕ) : -- --- CONCL ---
    (MatExp.step_pairsDep h).Nodup ∧ ∀ p : Fin h × Fin h,
      p ∈ MatExp.step_pairsDep h ↔
        p ∈ Finset.univ.filter (fun p : Fin h × Fin h => p.1 < p.2) := by -- --- PROOF ---
  constructor
  · refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · exact ((List.nodup_finRange h).filter _).map fun a b hab => (Prod.mk.inj hab).2
    -- different rows have different first entries
    · refine (List.nodup_finRange h).imp fun {i j} hij p hi hj => hij ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hi
      obtain ⟨_, _, hp⟩ := List.mem_map.1 hj
      exact (Prod.mk.inj hp).1.symm
  · intro p
    simp only [MatExp.step_pairsDep, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_filter, Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq]
    exact ⟨fun ⟨i, j, hij, hp⟩ => hp ▸ hij, fun hp => ⟨p.1, p.2, hp, rfl⟩⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.dependentTermsMatZonoFloat_outer (Z : Zonotope (Mat ℝ n n)) (r : ℝ)
    {M : Mat ℝ n n} (hM : M ∈ Z.toSet) : -- --- CONCL ---
    let out := MatExp.dependentTermsMatZonoFloat (𝕋 := ℝ) Z.c Z.G r
    r ^ 2 • (M * M) ∈ (⟨_, out.1.1, out.1.2⟩ : Zonotope (Mat ℝ n n)).toSet ∧
      1 + MatExp.expW M r ∈
        (⟨_, out.2.1, out.2.2⟩ : Zonotope (Mat ℝ n n)).toSet := by -- --- PROOF ---
  intro out
  -- the known enclosure, and the order of its pairs against the listed one
  obtain ⟨hsq, hsum⟩ := MatExp.dependentTermsMatZono_outer Z r hM
  set ind := Finset.univ.filter fun p : Fin Z.h × Fin Z.h => p.1 < p.2 with hind
  obtain ⟨nodup, mem⟩ := MatExp.aux_pairs Z.h
  let e₃ : Fin (MatExp.step_pairsDep Z.h).length ≃ Fin ind.card :=
    (nodup.getEquiv (MatExp.step_pairsDep Z.h)).trans
      ((Equiv.subtypeEquivRight mem).trans ind.equivFin)
  have pair : ∀ k : Fin (MatExp.step_pairsDep Z.h).length,
      (ind.equivFin.symm (e₃ k)).1 = (MatExp.step_pairsDep Z.h)[k] := fun k => by
    simp only [e₃, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  let e : Fin (Z.h + Z.h + (MatExp.step_pairsDep Z.h).length) ≃ Fin (Z.h + Z.h + ind.card) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) e₃).trans finSumFinEquiv)
  have low : ∀ i, e (Fin.castAdd _ i) = Fin.castAdd _ i := fun i => by
    simp [e]
  have high : ∀ k, e (Fin.natAdd _ k) = Fin.natAdd _ (e₃ k) := fun k => by
    simp [e]
  -- the exact operations of the reals
  have half : divUp (one : ℝ) (addUp one one) = 1 / 2 := by
    change (1 : ℝ) / (1 + 1) = 1 / 2
    norm_num
  have squares : ∀ a b : Fin n,
      (List.finRange Z.h).foldr (fun i acc => addUp ((Z.G i * Z.G i) a b) acc) (zero : ℝ)
        = ∑ i, (Z.G i * Z.G i) a b := fun a b => by
    rw [Fin.sum_univ_def, List.sum_eq_foldr, List.foldr_map]
    rfl
  have plus : ∀ x y : ℝ, addUp x y = x + y := fun _ _ => rfl
  have times : ∀ x y : ℝ, mulUp x y = x * y := fun _ _ => rfl
  -- the two centers
  have center : out.1.1 = (MatExp.dependentTermsMatZono Z r).zSq.c := by
    funext a b
    simp only [out, MatExp.dependentTermsMatZonoFloat, MatExp.aux_mul, half, squares]
    change (Z.c * Z.c) a b * (r * r) + (∑ i, (Z.G i * Z.G i) a b) * (1 / 2) * (r * r) = _
    simp only [MatExp.dependentTermsMatZono, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sum_apply, smul_eq_mul]
    ring
  have sumCenter : out.2.1 = (MatExp.dependentTermsMatZono Z r).zH.c := by
    funext a b
    have square : out.1.1 a b = (MatExp.dependentTermsMatZono Z r).zSq.c a b := by rw [center]
    change (((if a = b then (1 : ℝ) else 0) + Z.c a b * r)
      + out.1.1 a b * divUp (one : ℝ) (addUp one one)) = _
    rw [square, half]
    simp only [MatExp.dependentTermsMatZono, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul]
    ring
  -- the generators, block by block
  refine ⟨MatExp.aux_reordered _ e _ _ center (fun k => ?_) hsq,
    MatExp.aux_reordered _ e _ _ sumCenter (fun k => ?_) hsum⟩
  -- the first two blocks of each zonotope, then the block of the pairs
  all_goals
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      all_goals
        refine Eq.trans ?_ (congrArg _ (low _)).symm
        simp only [out, MatExp.dependentTermsMatZonoFloat, MatExp.dependentTermsMatZono,
          Fin.append_left, Fin.append_right, MatExp.aux_mul, half]
        funext a b
        erw [Fin.append_left]
        first
          | erw [Fin.append_left]
          | erw [Fin.append_right]
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, plus, times]
        ring
    -- the pairs, read through the order of the listed ones
    · refine Eq.trans ?_ (congrArg _ (high _)).symm
      simp only [out, MatExp.dependentTermsMatZonoFloat, MatExp.dependentTermsMatZono,
        Fin.append_right, MatExp.aux_mul, half]
      funext a b
      try erw [Fin.append_right]
      erw [pair]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, plus, times]
      ring


end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
