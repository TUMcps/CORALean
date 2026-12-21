module

public import CORALean.NN.Operations.VerifyFloat
public import CORALean.Global.Float.FoldlDotUp

@[expose] public section

/-!
# What a point the float set-based verification reports satisfies

`SetBasedNet.verify` reports `FALSIFIED` with a point `x` (and `y`) only through its confirm check,
in the branch and bound and in the attack around it, so the report is a candidate whose check holds
exactly, not rounded: `x` lies in the box of a case `c` (its ends as `round32` gives them, the ends
themselves for binary32 boxes), `y` is the network function `Φ` at `x`, and `y` lies in a polytope
of case `c`, every row `A_r y ≤ b_r` holding in the reals, since the check sums each row from the
left with every step rounded up. Nothing is said of the real network: `Φ` is the float function the
caller passes. Its `VERIFIED` is not sound at a guaranteed dtype
(`SetBasedNet.verify_verified_counterexample`).

## Inputs
* `enclose` – the network's output zonotope of an input zonotope
* `Φ` – the network's function
* `round32` – rounding to binary32
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `A` – rows of the unsafe polytopes, `P` polytopes of `K` rows
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options

## Hypotheses
* none

## Conclusion
* a reported `(x, y)` has `y = Φ x`, `x` in a case's box and `y` in a polytope of that case
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- What the confirm check certifies of a reported point and its output. -/
private def SetBasedNet.aux_Conf (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (f : Vec 𝕋 n × Vec 𝕋 k) : Prop :=
  f.2 = Φ f.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
    (∀ i, toReal (round32 (l i)) ≤ toReal (f.1 i) ∧ toReal (f.1 i) ≤ toReal (round32 (u i))) ∧
    ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) * toReal (f.2 j) ≤ toReal (b p r)

/-- An entry of a vector built entry by entry. -/
private theorem SetBasedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- The confirm check of one point certifies what it returns. -/
private theorem SetBasedNet.aux_confirm (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (x : Vector 𝕋 n) (f : Vec 𝕋 n × Vec 𝕋 k)
    (h : SetBasedNet.step_confirm Φ round32 lo hi A b pc x = some f) : -- --- CONCL ---
    SetBasedNet.aux_Conf Φ round32 lo hi A b pc f := by -- --- PROOF ---
  simp only [SetBasedNet.step_confirm] at h
  split_ifs at h with hits
  cases h
  obtain ⟨⟨⟨l, u⟩, c⟩, hmem, hc⟩ := List.any_eq_true.1 hits
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.mem_finRange, true_and] at hc
  obtain ⟨hbox, p, hp, hrows⟩ := hc
  refine ⟨?_, l, u, c, hmem, fun i => ?_, p, hp, fun r => ?_⟩
  · funext j
    exact SetBasedNet.aux_get_ofFn _ j
  · obtain ⟨h1, h2⟩ := hbox i trivial
    exact ⟨toReal_le_of_le h1, toReal_le_of_le h2⟩
  · refine le_trans ?_ (toReal_le_of_le (hrows r trivial))
    refine le_of_eq_of_le ?_ (sum_mul_le_foldl_addUp_mulUp _ _)
    simp only [SetBasedNet.aux_get_ofFn]


/-- A check of candidates certifies what it returns. -/
private theorem SetBasedNet.aux_check (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (m : ℕ) (pts : List (Vector 𝕋 n × ℕ)) (f : Vec 𝕋 n × Vec 𝕋 k)
    (h : SetBasedNet.step_check Φ round32 lo hi A b pc m pts = some f) : -- --- CONCL ---
    SetBasedNet.aux_Conf Φ round32 lo hi A b pc f := by -- --- PROOF ---
  simp only [SetBasedNet.step_check] at h
  obtain ⟨⟨x, _⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  exact SetBasedNet.aux_confirm Φ round32 lo hi A b pc x f hx

/-- A run reports only confirmed points. -/
private def SetBasedNet.aux_Good (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (run : SetBasedNet.VerifyRun 𝕋 n k) : Prop :=
  ∀ f, run.falsified = some f → SetBasedNet.aux_Conf Φ round32 lo hi A b pc f

/-- A batch reports only confirmed points. -/
private theorem SetBasedNet.aux_batch (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋)
    (batch : List (Vector 𝕋 n × Vector 𝕋 n × ℕ)) (f : Vec 𝕋 n × Vec 𝕋 k)
    (h : (SetBasedNet.step_batch enclose Φ round32 lo hi A b pc o batch).1 =
      some f) : -- --- CONCL ---
    SetBasedNet.aux_Conf Φ round32 lo hi A b pc f := by -- --- PROOF ---
  -- a point comes from the check of the open sets' candidates or of the point children
  unfold SetBasedNet.step_batch at h
  dsimp only at h
  repeat' split at h
  all_goals
    dsimp only at h
    first
      | cases h
        rename_i heq
        split at heq
        · cases heq
        · exact SetBasedNet.aux_check Φ round32 lo hi A b pc _ _ _ heq
      | cases h

/-- The branch and bound keeps a run reporting only confirmed points. -/
private theorem SetBasedNet.aux_branch (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (fuel : ℕ) : -- --- CONCL ---
    ∀ (Q : List (Vector 𝕋 n × Vector 𝕋 n × ℕ)) (run : SetBasedNet.VerifyRun 𝕋 n k),
      SetBasedNet.aux_Good Φ round32 lo hi A b pc run →
      SetBasedNet.aux_Good Φ round32 lo hi A b pc
        (SetBasedNet.step_branch enclose Φ round32 lo hi A b pc o run fuel
          Q) := by -- --- PROOF ---
  induction fuel with
  | zero =>
    intro Q run hrun
    cases Q with
    | nil => exact hrun
    | cons q Q => exact hrun
  | succ fuel ih =>
    intro Q run hrun
    cases Q with
    | nil => exact hrun
    | cons q Q =>
      rw [SetBasedNet.step_branch]
      dsimp only
      split
      · rename_i f' hf'
        intro f hf
        cases hf
        exact SetBasedNet.aux_batch enclose Φ round32 lo hi A b pc o _ _ hf'
      · exact ih _ _ hrun
      · exact List.cons_ne_nil q Q


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_falsified (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) : -- --- CONCL ---
    ∀ xy ∈ (SetBasedNet.verify enclose Φ round32 lo hi A b pc o).falsified,
      xy.2 = Φ xy.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
        (∀ i, toReal (round32 (l i)) ≤ toReal (xy.1 i) ∧
          toReal (xy.1 i) ≤ toReal (round32 (u i))) ∧
        ∃ p, pc p = c ∧
          ∀ r, ∑ j, toReal (A p r j) * toReal (xy.2 j) ≤ toReal (b p r) := by -- --- PROOF ---
  -- every run of the branch and bound and of the attack reports only confirmed points
  suffices hG : SetBasedNet.aux_Good Φ round32 lo hi A b pc
      (SetBasedNet.verify enclose Φ round32 lo hi A b pc o) from fun xy hxy => hG xy hxy
  have hb := SetBasedNet.aux_branch enclose Φ round32 lo hi A b pc o
  have hc := SetBasedNet.aux_check Φ round32 lo hi A b pc
  have hE : ∀ run : SetBasedNet.VerifyRun 𝕋 n k, run.falsified = none →
      SetBasedNet.aux_Good Φ round32 lo hi A b pc run := by
    intro run hr f hf
    rw [hr] at hf
    cases hf
  -- the first batch, the attack, the branch and bound and the attack again, case by case
  unfold SetBasedNet.verify SetBasedNet.step_attack
  dsimp only
  repeat' split
  all_goals
    first
      | exact hE _ rfl
      | exact hb _ _ _ (hE _ rfl)
      | exact hb _ _ _ (hb _ _ _ (hE _ rfl))
      | exact fun f hf => hc _ _ _ hf
      | intro f hf
        cases hf
        rename_i heq
        split at heq
        · exact hc _ _ _ heq
        · cases heq

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
