module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyContainmentFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoGeneratorsMem
public import CORALean.Global.Float.FoldlDotUp

@[expose] public section

/-!
# The distance out of a safe set bounds the excess of every point

No output of the set exceeds a halfspace by more than `LinearSys.verifyContainmentFloat`; a value of
at most 0 shows that the set is contained.

## Inputs
* `Z` – float zonotope with a box
* `P` – halfspaces of a safe set
* `x` – output of the set
* `ab` – one of the halfspaces

## Hypotheses
* `hx` – `x` lies in the set
* `hab` – `ab` is a halfspace of `P`

## Conclusion
* `a'x - b` is at most the float distance
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The sum of the magnitudes along `a` covers the generators at any factors. -/
private theorem LinearSys.aux_width (a : Vec 𝕋 q) (gs : List (Vec 𝕋 q)) : -- --- CONCL ---
    ∀ (s : 𝕋), toReal s + (gs.map fun g => |∑ i, toReal (a i) * toReal (g i)|).sum ≤
      toReal (gs.foldl (fun s g => addUp s (maximum (absolute (LinearSys.verifyDotFloat a g))
        (absolute (LinearSys.verifyDotFloat (-a) g)))) s) := by -- --- PROOF ---
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro s
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    refine le_trans ?_ (ih _)
    have h1 : ∑ i, toReal (a i) * toReal (g i) ≤ toReal (LinearSys.verifyDotFloat a g) :=
      sum_mul_le_foldl_addUp_mulUp a g
    -- the same along `-a`
    have h2 : ∑ i, toReal ((-a) i) * toReal (g i) ≤ toReal (LinearSys.verifyDotFloat (-a) g) :=
      sum_mul_le_foldl_addUp_mulUp (-a) g
    have hneg : ∑ i, toReal ((-a) i) * toReal (g i) = -∑ i, toReal (a i) * toReal (g i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show (-a) i = neg (a i) from rfl, toReal_neg, neg_mul]
    rw [hneg] at h2
    have h3 := add_le_addUp s (maximum (absolute (LinearSys.verifyDotFloat a g))
      (absolute (LinearSys.verifyDotFloat (-a) g)))
    rw [toReal_maximum, toReal_absolute, toReal_absolute] at h3
    have h4 : |∑ i, toReal (a i) * toReal (g i)| ≤
        max |toReal (LinearSys.verifyDotFloat a g)| |toReal (LinearSys.verifyDotFloat (-a) g)| :=
      abs_le'.mpr ⟨(h1.trans (le_abs_self _)).trans (le_max_left _ _),
        (h2.trans (le_abs_self _)).trans (le_max_right _ _)⟩
    linarith

/-- The largest of a fold covers its start and every entry. -/
private theorem LinearSys.aux_foldl_maximum {α : Type} (f : α → 𝕋) : -- --- CONCL ---
    ∀ (l : List α) (d : 𝕋), toReal d ≤ toReal (l.foldl (fun d x => maximum d (f x)) d) ∧
      ∀ x ∈ l, toReal (f x) ≤ toReal (l.foldl (fun d x => maximum d (f x)) d) := by -- --- PROOF ---
  intro l
  induction l with
  | nil => exact fun d => ⟨le_rfl, by simp⟩
  | cons y l ih =>
    intro d
    obtain ⟨h1, h2⟩ := ih (maximum d (f y))
    rw [toReal_maximum] at h1
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.sub_le_verifyContainmentFloat {Z : LinearSys.VerifyZono 𝕋 q}
    {P : LinearSys.VerifyPolytope 𝕋 q} {x : Vec ℝ q} (hx : x ∈ Z.toSet) {ab : Vec 𝕋 q × 𝕋}
    (hab : ab ∈ P.rows) : -- --- CONCL ---
    ∑ i, toReal (ab.1 i) * x i - toReal ab.2 ≤
      toReal (LinearSys.verifyContainmentFloat Z P) := by -- --- PROOF ---
  -- the box holds a point, so it has no negative width
  have hr : ∀ i, 0 ≤ toReal (Z.r i) := by
    obtain ⟨_, _, e, he, _⟩ := hx
    exact fun i => (abs_nonneg _).trans (he i)
  obtain ⟨β, hβ, hx⟩ := (LinearSys.VerifyZono.mem_toSet_iff hr x).mp hx
  refine le_trans ?_ ((LinearSys.aux_foldl_maximum _ P.rows _).2 ab hab)
  set width := LinearSys.verifyWidthFloat ab.1 Z.generators
  -- the center and the generators along the normal
  have hc : ∑ i, toReal (ab.1 i) * toReal (Z.c i) ≤ toReal (LinearSys.verifyDotFloat ab.1 Z.c) :=
    sum_mul_le_foldl_addUp_mulUp ab.1 Z.c
  have hg : ∑ i, toReal (ab.1 i) * ∑ j, toReal (Z.generators[j] i) * β j ≤ toReal width := by
    have h := LinearSys.aux_width ab.1 Z.generators zero
    rw [toReal_zero, zero_add] at h
    change _ ≤ toReal width at h
    refine le_trans ?_ h
    rw [← Fin.sum_univ_fun_getElem]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    -- each generator by its factor in `[-1, 1]`
    calc ∑ i, toReal (ab.1 i) * (toReal (Z.generators[j] i) * β j)
        = (∑ i, toReal (ab.1 i) * toReal (Z.generators[j] i)) * β j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ |∑ i, toReal (ab.1 i) * toReal (Z.generators[j] i)| * |β j| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (hβ j)
  have h1 := add_le_addUp (neg ab.2) (LinearSys.verifyDotFloat ab.1 Z.c)
  have h2 := add_le_addUp (addUp (neg ab.2) (LinearSys.verifyDotFloat ab.1 Z.c)) width
  rw [toReal_neg] at h1
  simp only [hx, mul_add, Finset.sum_add_distrib]
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
