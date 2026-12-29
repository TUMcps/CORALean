module

public import Batteries.Data.Vector.Lemmas
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.DependentTermsZonoFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.OrderedPairs
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsMatOuter
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# The dependent terms rounded outward hold the square and the sum of every member

With `M = C + Σ βᵢ Gᵢ + E₀`, `E₀` in the error box, the square of the first part is
`C² + ½ Σ Gᵢ² + Σ βᵢ (C Gᵢ + Gᵢ C) + Σ (2 βᵢ² - 1) Gᵢ²/2 + Σ_{i<j} βᵢ βⱼ (Gᵢ Gⱼ + Gⱼ Gᵢ)`, whose
coefficients are within one, and the products with `E₀` lie in the box of the result.

## Inputs
* `Z` – matrix zonotope
* `r` – step
* `M` – matrix

## Hypotheses
* `hM` – matrix in the matrix zonotope

## Conclusion
* `(r M)²` and `1 + r M + (r M)²/2` lie in the two sets
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The product of two point matrices lies between its bounds. -/
private theorem aux_product (A B : Mat 𝕋 n n) :
    toRealMat A * toRealMat B ∈ (MatExp.step_product A B).toSet := by
  rw [MatExp.step_product, Interval.materialiseMat_eq]
  refine CORALean.Real.Interval.mem_mat_iff.mpr fun i j => ?_
  rw [Matrix.mul_apply]
  exact ⟨dotDown_le _ _, le_dotUp _ _⟩

/-- Half a member lies in the halved bounds. -/
private theorem aux_halve {I : Interval (Mat 𝕋 n n)} {X : Mat ℝ n n}
    (hX : X ∈ I.toSet) : -- --- CONCL ---
    (1 / 2 : ℝ) • X ∈ (MatExp.step_halve I).toSet := by -- --- PROOF ---
  refine CORALean.Real.Interval.mem_mat_iff.mpr fun i j => ?_
  have h := CORALean.Real.Interval.mem_mat_iff.mp hX i j
  have h1 : toReal (I.inf i j) ≤ X i j := h.1
  have h2 : X i j ≤ toReal (I.sup i j) := h.2
  show toReal (half (I.inf i j)) ≤ (1 / 2 : ℝ) * X i j
    ∧ (1 / 2 : ℝ) * X i j ≤ toReal (half (I.sup i j))
  rw [toReal_half, toReal_half]
  constructor <;> linarith

/-- The set of bounds holds every zonotope between them with a point of the box. -/
private theorem aux_ofBounds {h : ℕ} {c : Interval (Mat 𝕋 n n)} {G : Fin h → Interval (Mat 𝕋 n n)}
    {E : Interval (Mat 𝕋 n n)} {c₀ : Mat ℝ n n} {G₀ : Fin h → Mat ℝ n n} {e : Mat ℝ n n}
    (hc : c₀ ∈ c.toSet) (hG : ∀ k, G₀ k ∈ (G k).toSet) (he : e ∈ E.toSet) {γ : Fin h → ℝ}
    (hγ : ∀ k, |γ k| ≤ 1) : -- --- CONCL ---
    c₀ + ∑ k, γ k • G₀ k + e ∈ (MatExp.step_ofBounds c G E).toSet := by -- --- PROOF ---
  unfold MatExp.step_ofBounds
  simp only [Zonotope.materialiseMat_eq, Interval.materialiseMat_eq, Vector.get_ofFn]
  exact Zonotope.ofEntryBoundsMat_outer (⟨h, c₀, G₀⟩ : CORALean.Real.Zonotope (Mat ℝ n n)) E
    (fun i j => CORALean.Real.Interval.mem_mat_iff.mp hc i j)
    (fun k i j => CORALean.Real.Interval.mem_mat_iff.mp (hG k) i j)
    (Set.add_mem_add ⟨γ, hγ, rfl⟩ he)

/-- A double sum is that of the equal indices and of both orders of the listed pairs. -/
private theorem aux_sum_pairs {α : Type} [AddCommMonoid α] {h : ℕ}
    (f : Fin h → Fin h → α) : -- --- CONCL ---
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ k : Fin (MatExp.orderedPairs h).length,
      (f (MatExp.orderedPairs h)[k].1 (MatExp.orderedPairs h)[k].2
        + f (MatExp.orderedPairs h)[k].2 (MatExp.orderedPairs h)[k].1) := by -- --- PROOF ---
  obtain ⟨nodup, mem⟩ := MatExp.orderedPairs_nodup_mem h
  -- the sum over the list is one over the pairs `i < j`
  have hlist : ∀ g : Fin h × Fin h → α, ∑ k : Fin (MatExp.orderedPairs h).length,
      g (MatExp.orderedPairs h)[k] = ∑ p ∈ Finset.univ.filter (fun p => p.1 < p.2), g p := by
    intro g
    have hset : (MatExp.orderedPairs h).toFinset = Finset.univ.filter (fun p => p.1 < p.2) :=
      Finset.ext fun p => by rw [List.mem_toFinset]; exact mem p
    rw [← hset, List.sum_toFinset _ nodup, ← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map _ _
  rw [hlist fun p => f p.1 p.2 + f p.2 p.1, Finset.sum_add_distrib]
  -- the pairs `i > j` are the swapped ones
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin h × Fin h => p.1 < p.2), f p.2 p.1
      = ∑ p ∈ Finset.univ.filter (fun p : Fin h × Fin h => p.2 < p.1), f p.1 p.2 :=
    Finset.sum_nbij' Prod.swap Prod.swap (by simp) (by simp) (by simp) (by simp) (by simp)
  have hdiag : ∑ i, f i i
      = ∑ p ∈ Finset.univ.filter (fun p : Fin h × Fin h => p.1 = p.2), f p.1 p.2 :=
    Finset.sum_nbij' (fun i => (i, i)) Prod.fst (by simp) (by simp) (by simp)
      (by rintro ⟨a, b⟩ h; simpa using h) (by simp)
  rw [hswap, hdiag, ← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin h × Fin h => p.1 = p.2) fun p => f p.1 p.2]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun p : Fin h × Fin h =>
    ¬ p.1 = p.2) (fun p => p.1 < p.2) fun p => f p.1 p.2]
  simp only [Finset.filter_filter]
  refine congrArg₂ _ (Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl)
    (Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl) <;>
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> omega

/-- The square of a point of a zonotope by the blocks of its generators. -/
private theorem aux_square {h : ℕ} (C : Mat ℝ n n) (G : Fin h → Mat ℝ n n)
    (β : Fin h → ℝ) : -- --- CONCL ---
    (C + ∑ i, β i • G i) * (C + ∑ i, β i • G i)
      = (C * C + (1 / 2 : ℝ) • ∑ i, G i * G i) + (∑ i, β i • (C * G i + G i * C)
        + ∑ i, (2 * β i ^ 2 - 1) • ((1 / 2 : ℝ) • (G i * G i))
        + ∑ k : Fin (MatExp.orderedPairs h).length,
          (β (MatExp.orderedPairs h)[k].1 * β (MatExp.orderedPairs h)[k].2)
            • (G (MatExp.orderedPairs h)[k].1 * G (MatExp.orderedPairs h)[k].2
              + G (MatExp.orderedPairs h)[k].2 * G (MatExp.orderedPairs h)[k].1))
        := by -- --- PROOF ---
  have hmul : (∑ i, β i • G i) * (∑ i, β i • G i)
      = ∑ i, ∑ j, (β i * β j) • (G i * G j) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [smul_mul_smul_comm]
  have hdiag : ∑ i, (β i * β i) • (G i * G i) = (1 / 2 : ℝ) • ∑ i, G i * G i
      + ∑ i, (2 * β i ^ 2 - 1) • ((1 / 2 : ℝ) • (G i * G i)) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  -- the products with the center
  have hlin : C * (∑ i, β i • G i) + (∑ i, β i • G i) * C = ∑ i, β i • (C * G i + G i * C) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, smul_add]
  have hpairs : ∀ k : Fin (MatExp.orderedPairs h).length,
      (β (MatExp.orderedPairs h)[k].1 * β (MatExp.orderedPairs h)[k].2)
          • (G (MatExp.orderedPairs h)[k].1 * G (MatExp.orderedPairs h)[k].2)
        + (β (MatExp.orderedPairs h)[k].2 * β (MatExp.orderedPairs h)[k].1)
          • (G (MatExp.orderedPairs h)[k].2 * G (MatExp.orderedPairs h)[k].1)
      = (β (MatExp.orderedPairs h)[k].1 * β (MatExp.orderedPairs h)[k].2)
        • (G (MatExp.orderedPairs h)[k].1 * G (MatExp.orderedPairs h)[k].2
          + G (MatExp.orderedPairs h)[k].2 * G (MatExp.orderedPairs h)[k].1) := fun k => by
    rw [smul_add, mul_comm (β (MatExp.orderedPairs h)[k].2)]
  rw [add_mul, mul_add, mul_add, hmul, aux_sum_pairs, hdiag,
    Finset.sum_congr rfl fun k _ => hpairs k, ← hlin]
  abel


-- =======================================  MAIN THEOREM  ======================================= --

-- one proof over every `let` of the algorithm
set_option maxHeartbeats 400000 in
theorem MatExp.dependentTermsZonoFloat_outer (Z : Zonotope (Mat 𝕋 n n)) (r : 𝕋) {M : Mat ℝ n n}
    (hM : M ∈ Z.toSet) : -- --- CONCL ---
    (toReal r • M) * (toReal r • M) ∈ (MatExp.dependentTermsZonoFloat Z r).1.toSet ∧
      1 + toReal r • M + (1 / 2 : ℝ) • ((toReal r • M) * (toReal r • M))
        ∈ (MatExp.dependentTermsZonoFloat Z r).2.toSet := by -- --- PROOF ---
  have hM' := Zonotope.matInterval_contains Z hM
  set C : Mat ℝ n n := toRealMat Z.c with hC
  set G : Fin Z.h → Mat ℝ n n := fun i => toRealMat (Z.G i) with hG
  obtain ⟨β, hβ, E₀, hE₀, hMe⟩ : ∃ β : Fin Z.h → ℝ, (∀ i, |β i| ≤ 1) ∧
      ∃ E₀ ∈ Z.I_error.toSet, M = C + ∑ i, β i • G i + E₀ := by
    obtain ⟨_, ⟨β, hβ, rfl⟩, E₀, hE₀, rfl⟩ := hM
    exact ⟨β, hβ, E₀, hE₀, rfl⟩
  subst hMe
  set N : Mat ℝ n n := C + ∑ i, β i • G i with hN
  set ρ := toReal r with hρ
  -- 1. the factor `r²`
  have hr2 : toReal (mulDown r r) ≤ ρ * ρ ∧ ρ * ρ ≤ toReal (mulUp r r) :=
    ⟨mulDown_le_mul _ _, mul_le_mulUp _ _⟩
  have hscale : ∀ {I : Interval (Mat 𝕋 n n)} {X : Mat ℝ n n}, X ∈ I.toSet →
      (ρ * ρ) • X ∈ (Interval.smul (mulDown r r) (mulUp r r) I).toSet := fun hX =>
    Interval.smul_outer hr2.1 hr2.2 _ hX
  -- 2. the center and the three blocks of generators
  set pairs := MatExp.orderedPairs Z.h with hpairs
  set squares := Vector.ofFn fun i => MatExp.step_product (Z.G i) (Z.G i) with hsquares
  have hsq : ∀ i, G i * G i ∈ (squares.get i).toSet := fun i => by
    rw [hsquares, Vector.get_ofFn]; exact aux_product _ _
  set sum : Interval (Mat 𝕋 n n) := ⟨fun a b => sumDown fun i => (squares.get i).inf a b,
    fun a b => sumUp fun i => (squares.get i).sup a b⟩ with hsum
  have hsumm : ∑ i, G i * G i ∈ sum.toSet := by
    refine CORALean.Real.Interval.mem_mat_iff.mpr fun a b => ?_
    rw [Matrix.sum_apply]
    have h := fun i => CORALean.Real.Interval.mem_mat_iff.mp (hsq i) a b
    exact ⟨(sumDown_le_sum _).trans (Finset.sum_le_sum fun i _ => (h i).1),
      (Finset.sum_le_sum fun i _ => (h i).2).trans (sum_le_sumUp _)⟩
  -- the center, from the square of the center and half those of the generators
  set center := (Interval.matPlus (Interval.smul (mulDown r r) (mulUp r r)
    (MatExp.step_product Z.c Z.c)) (Interval.smul (mulDown r r) (mulUp r r)
      (MatExp.step_halve sum))).materialiseMat with hcenter
  set c₀ : Mat ℝ n n := (ρ * ρ) • (C * C) + (ρ * ρ) • ((1 / 2 : ℝ) • ∑ i, G i * G i) with hc₀
  have hc : c₀ ∈ center.toSet := by
    rw [hcenter, Interval.materialiseMat_eq]
    exact Interval.matPlus_outer _ _ (hscale (aux_product _ _)) (hscale (aux_halve hsumm))
  set linear := Vector.ofFn fun i => (Interval.smul (mulDown r r) (mulUp r r)
    (Interval.matPlus (MatExp.step_product Z.c (Z.G i))
      (MatExp.step_product (Z.G i) Z.c))).materialiseMat with hlinear
  set diag := fun i => Interval.smul (mulDown r r) (mulUp r r)
    (MatExp.step_halve (squares.get i)) with hdiag
  set mixed := fun k : Fin pairs.length => Interval.smul (mulDown r r) (mulUp r r)
    (Interval.matPlus (MatExp.step_product (Z.G pairs[k].1) (Z.G pairs[k].2))
      (MatExp.step_product (Z.G pairs[k].2) (Z.G pairs[k].1))) with hmixed
  -- all generators, and their real counterparts
  set gens := Vector.ofFn fun k =>
    (Fin.append (Fin.append linear.get diag) mixed k).materialiseMat with hgens
  set g₀ : Fin (Z.h + Z.h + pairs.length) → Mat ℝ n n := Fin.append
    (Fin.append (fun i => (ρ * ρ) • (C * G i + G i * C))
      (fun i => (ρ * ρ) • ((1 / 2 : ℝ) • (G i * G i))))
    (fun k => (ρ * ρ) • (G pairs[k].1 * G pairs[k].2 + G pairs[k].2 * G pairs[k].1)) with hg₀
  have hg : ∀ k, g₀ k ∈ (gens.get k).toSet := by
    intro k
    rw [hgens, Vector.get_ofFn, Interval.materialiseMat_eq]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [hg₀, Fin.append_left, hlinear, Vector.get_ofFn, Interval.materialiseMat_eq]
        exact hscale (Interval.matPlus_outer _ _ (aux_product _ _) (aux_product _ _))
      · simp only [hg₀, Fin.append_left, Fin.append_right, hdiag]
        exact hscale (aux_halve (hsq i))
    · simp only [hg₀, Fin.append_right, hmixed]
      exact hscale (Interval.matPlus_outer _ _ (aux_product _ _) (aux_product _ _))
  -- 3. the coefficients
  set γ : Fin (Z.h + Z.h + pairs.length) → ℝ := Fin.append
    (Fin.append β fun i => 2 * β i ^ 2 - 1) (fun k => β pairs[k].1 * β pairs[k].2) with hγ
  have hγ1 : ∀ k, |γ k| ≤ 1 := by
    intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simpa only [hγ, Fin.append_left] using hβ i
      · simp only [hγ, Fin.append_left, Fin.append_right]
        have h := (sq_le_one_iff_abs_le_one _).mpr (hβ i)
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (β i)]
    · simp only [hγ, Fin.append_right, abs_mul]
      exact mul_le_one₀ (hβ _) (abs_nonneg _) (hβ _)
  have hsplit : ∀ f : Fin (Z.h + Z.h + pairs.length) → Mat ℝ n n, ∑ k, γ k • f k
      = ∑ i, β i • f (Fin.castAdd _ (Fin.castAdd _ i))
        + ∑ i, (2 * β i ^ 2 - 1) • f (Fin.castAdd _ (Fin.natAdd _ i))
        + ∑ k, (β pairs[k].1 * β pairs[k].2) • f (Fin.natAdd _ k) := by
    intro f
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [hγ, Fin.append_left, Fin.append_right]
  -- the square of the part without the box
  have hNN : (ρ * ρ) • (N * N) = c₀ + ∑ k, γ k • g₀ k := by
    rw [hsplit, hN, aux_square]
    simp only [hc₀, hg₀, Fin.append_left, Fin.append_right, smul_add, Finset.smul_sum]
    simp only [smul_comm (ρ * ρ)]
    rfl
  -- 4. the box
  set box := (Interval.smul (mulDown r r) (mulUp r r) (Interval.matPlus
    (Interval.matMul Z.I_error Z.matInterval) (Interval.matMul ({ Z with
      I_error := Interval.point fun _ _ => zero } : Zonotope (Mat 𝕋 n n)).matInterval
        Z.I_error))).materialiseMat with hbox
  set e₀ : Mat ℝ n n := (ρ * ρ) • (E₀ * (N + E₀) + N * E₀) with he₀
  have he : e₀ ∈ box.toSet := by
    rw [hbox, Interval.materialiseMat_eq]
    refine hscale (Interval.matPlus_outer _ _ (Interval.matMul_outer _ _ hE₀ hM')
      (Interval.matMul_outer _ _ (Zonotope.matInterval_contains _ ?_) hE₀))
    refine ⟨N, ⟨β, hβ, rfl⟩, 0, ?_, add_zero N⟩
    refine CORALean.Real.Interval.mem_mat_iff.mpr fun i j => ?_
    show toReal (zero : 𝕋) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
    rw [toReal_zero]
    exact ⟨le_rfl, le_rfl⟩
  -- the whole square
  have hsquare : (ρ • (N + E₀)) * (ρ • (N + E₀)) = c₀ + ∑ k, γ k • g₀ k + e₀ := by
    rw [smul_mul_smul_comm, ← hNN, he₀, ← smul_add]
    congr 1
    noncomm_ring
  refine ⟨hsquare ▸ aux_ofBounds hc hg he hγ1, ?_⟩
  -- 5. the sum: half the square, and `r M` in the center, the first generators and the box
  have hpoint : ∀ X : Mat 𝕋 n n, toRealMat X ∈ (Interval.point X).toSet := fun X =>
    Interval.mem_point (α := Mat 𝕋 n n) X
  have hrG : ∀ X : Mat 𝕋 n n, ρ • toRealMat X
      ∈ (Interval.smul r r (Interval.point X)).toSet := fun X =>
    Interval.smul_outer le_rfl le_rfl _ (hpoint X)
  have hzeroMat : toRealMat (fun _ _ => zero : Mat 𝕋 n n) = 0 := by
    funext i j; exact toReal_zero
  have hr0 : (0 : Mat ℝ n n) ∈ (Interval.smul r r (Interval.point fun _ _ => zero) :
      Interval (Mat 𝕋 n n)).toSet := by
    have h := hrG fun _ _ => zero
    rwa [hzeroMat, smul_zero] at h
  have hone : (1 : Mat ℝ n n) ∈ (Interval.point fun i j => if i = j then one else zero :
      Interval (Mat 𝕋 n n)).toSet := by
    have h := hpoint fun i j => if i = j then one else zero
    have e : toRealMat (fun i j => if i = j then one else zero : Mat 𝕋 n n) = 1 := by
      funext i j
      rw [Matrix.one_apply]
      show toReal (if i = j then (one : 𝕋) else zero) = _
      split_ifs <;> simp [toReal_one, toReal_zero]
    rwa [e] at h
  -- the generators of `r M`, padded with zeros
  set ext : Fin (Z.h + Z.h + pairs.length) → Mat ℝ n n := Fin.append
    (Fin.append (fun i => ρ • G i) fun _ => 0) (fun _ => 0) with hext
  have hsum' : 1 + ρ • (N + E₀) + (1 / 2 : ℝ) • ((ρ • (N + E₀)) * (ρ • (N + E₀)))
      = (1 + ρ • C + (1 / 2 : ℝ) • c₀) + ∑ k, γ k • ((1 / 2 : ℝ) • g₀ k + ext k)
        + (ρ • E₀ + (1 / 2 : ℝ) • e₀) := by
    have h1 : ∑ k, γ k • ext k = ρ • ∑ i, β i • G i := by
      rw [hsplit, Finset.smul_sum]
      simp only [hext, Fin.append_left, Fin.append_right, smul_zero, Finset.sum_const_zero,
        add_zero, smul_comm ρ]
    have h2 : ∑ k, γ k • ((1 / 2 : ℝ) • g₀ k + ext k)
        = (1 / 2 : ℝ) • ∑ k, γ k • g₀ k + ρ • ∑ i, β i • G i := by
      rw [← h1, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_add, smul_comm (γ k)]
    rw [hsquare, h2, hN]
    simp only [smul_add]
    abel
  -- every part lies in its bounds
  rw [hsum']
  refine aux_ofBounds (Interval.matPlus_outer _ _ (Interval.matPlus_outer _ _ hone (hrG _))
    (aux_halve hc)) (fun k => ?_) (Interval.matPlus_outer _ _
      (Interval.smul_outer le_rfl le_rfl _ hE₀) (aux_halve he)) hγ1
  refine Interval.matPlus_outer _ _ (aux_halve (hg k)) ?_
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · have h : ext (Fin.castAdd _ (Fin.castAdd _ i)) = ρ • G i := by
        simp only [hext, Fin.append_left]
      simp only [Fin.append_left]
      exact (congrArg (· ∈ _) h).mpr (hrG _)
    · have h : ext (Fin.castAdd _ (Fin.natAdd _ i)) = 0 := by
        simp only [hext, Fin.append_left, Fin.append_right]
      simp only [Fin.append_left, Fin.append_right]
      exact (congrArg (· ∈ _) h).mpr hr0
  · have h : ext (Fin.natAdd _ k) = 0 := by simp only [hext, Fin.append_right]
    simp only [Fin.append_right]
    exact (congrArg (· ∈ _) h).mpr hr0

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
