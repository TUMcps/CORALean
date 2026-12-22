module

public import CORALean.NN.Operations.VerifyFloat
public import CORALean.NN.Theorems.SetBasedNetCheckPointsConfirmed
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
caller passes. Its `VERIFIED` is `SetBasedNet.verify_verified`'s.

## Inputs
* `E` – the network's output zonotopes and the input generators
* `bounding` – the bounding of the check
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

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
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

/-- A run reports only confirmed points. -/
private def SetBasedNet.aux_Good (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (run : SetBasedNet.VerifyRun 𝕋 n k) : Prop :=
  ∀ f, run.falsified = some f → SetBasedNet.aux_Conf Φ round32 lo hi A b pc f

/-- A batch reports only confirmed points. -/
private theorem SetBasedNet.aux_batch (E : SetBasedNet.Enclosures 𝕋 n k)
    (bounding : SetBasedNet.Bounding 𝕋 n) (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (it : ℕ)
    (batch : List (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side)) (f : Vec 𝕋 n × Vec 𝕋 k)
    (h : (SetBasedNet.step_batch E bounding Φ round32 lo hi A b pc o it batch).1 =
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
        · exact SetBasedNet.checkPoints_confirmed Φ round32 lo hi A b pc _ _ _ heq
      | cases h

/-- The branch and bound keeps a run reporting only confirmed points. -/
private theorem SetBasedNet.aux_branch (E : SetBasedNet.Enclosures 𝕋 n k)
    (bounding : SetBasedNet.Bounding 𝕋 n) (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (fuel : ℕ) : -- --- CONCL ---
    ∀ (Q : List (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side))
      (run : SetBasedNet.VerifyRun 𝕋 n k),
      SetBasedNet.aux_Good Φ round32 lo hi A b pc run →
      SetBasedNet.aux_Good Φ round32 lo hi A b pc
        (SetBasedNet.step_branch E bounding Φ round32 lo hi A b pc o run fuel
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
        exact SetBasedNet.aux_batch E bounding Φ round32 lo hi A b pc o _ _ _ hf'
      · exact ih _ _ hrun
      · exact List.cons_ne_nil q Q


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_falsified (E : SetBasedNet.Enclosures 𝕋 n k)
    (bounding : SetBasedNet.Bounding 𝕋 n) (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) : -- --- CONCL ---
    ∀ xy ∈ (SetBasedNet.verify E bounding Φ round32 lo hi A b pc o).falsified,
      xy.2 = Φ xy.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
        (∀ i, toReal (round32 (l i)) ≤ toReal (xy.1 i) ∧
          toReal (xy.1 i) ≤ toReal (round32 (u i))) ∧
        ∃ p, pc p = c ∧
          ∀ r, ∑ j, toReal (A p r j) * toReal (xy.2 j) ≤ toReal (b p r) := by -- --- PROOF ---
  -- every run of the branch and bound and of the attack reports only confirmed points
  suffices hG : SetBasedNet.aux_Good Φ round32 lo hi A b pc
      (SetBasedNet.verify E bounding Φ round32 lo hi A b pc o) from fun xy hxy => hG xy hxy
  have hb := SetBasedNet.aux_branch E bounding Φ round32 lo hi A b pc o
  have hc := SetBasedNet.checkPoints_confirmed Φ round32 lo hi A b pc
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
