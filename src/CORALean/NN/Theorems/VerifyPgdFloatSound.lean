module

public import CORALean.NN.Operations.VerifyPgdFloat
public import CORALean.NN.Theorems.SetBasedNetConfirmSound

@[expose] public section

/-!
# A counterexample of CORA.cpp's attacks is real

`found` is written in one place, the confirm check, so every counterexample `verifyPgd` returns
satisfies `confirm_sound`: its output is the network's at the input, the input lies in an input
box, and the output meets every row of a polytope of that box's case, whatever the search did.

## Inputs
* `layers` – layers the gradient runs on
* `Φ` – network
* `round32` – rounding to binary32
* `lo` – lower bounds of the input boxes
* `hi` – upper bounds of the input boxes
* `A` – normals of the unsafe polytopes
* `b` – offsets of the unsafe polytopes
* `pc` – input box of each polytope
* `o` – options
* `draws` – random draws

## Hypotheses
* none

## Conclusion
* every counterexample found is one of the network and the unsafe sets
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A run whose counterexample, if any, came out of the confirm check. -/
private def SetBasedNet.aux_Confirmed (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (found : Option (Vec 𝕋 n × Vec 𝕋 k)) : Prop :=
  ∀ f ∈ found, ∃ x, SetBasedNet.confirm (K := fun _ => K) Φ round32 lo hi A b pc x = some f

section

variable (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool)) (Φ : Vec 𝕋 n → Vec 𝕋 k)
  (round32 : SetBasedNet.Round32 𝕋) (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k)
  (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (o : SetBasedNet.PgdOptions 𝕋)
  (draws : List (Array (Vector 𝕋 n)))

omit [SoundFloatArithmetic 𝕋] in
/-- The rows confirmed one after the other. -/
private theorem SetBasedNet.aux_confirmRows (m : ℕ) (xs : Array (Vector 𝕋 n))
    (loss : Array (Option 𝕋)) : -- --- CONCL ---
    SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc
      (SetBasedNet.step_confirmRows Φ round32 lo hi A b pc m xs loss).1 := by -- --- PROOF ---
  unfold SetBasedNet.step_confirmRows
  refine List.foldlRecOn _ _ (motive := fun s : Option (Vec 𝕋 n × Vec 𝕋 k) × ℕ =>
    SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc s.1) (by simp [SetBasedNet.aux_Confirmed]) ?_
  rintro ⟨found, checks⟩ hs i _
  dsimp only
  split
  · intro f hf
    exact ⟨_, hf⟩
  · exact hs

omit [SoundFloatArithmetic 𝕋] in
/-- A descent keeps the property. -/
private theorem SetBasedNet.aux_descend (rows : Array (SetBasedNet.PgdRow 𝕋 n)) (decayed : ℕ → Bool)
    (adam : Bool) (steps : ℕ) (x bx : Array (Vector 𝕋 n)) (bl : Array (Option 𝕋))
    (run : SetBasedNet.PgdRun 𝕋 n k)
    (h : SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc run.found) : -- --- CONCL ---
    SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc (SetBasedNet.step_descend layers Φ round32
      lo hi A b pc o rows decayed adam steps x bx bl run).2.2.2.found := by -- --- PROOF ---
  unfold SetBasedNet.step_descend
  dsimp only
  -- the state's run keeps it through every step
  refine List.foldlRecOn _ _ (motive := fun s : Array (Vector 𝕋 n) × Array (Vector 𝕋 n) ×
      Array (Option 𝕋) × Array (Vector 𝕋 n) × Array (Vector 𝕋 n) × Array (Vector 𝕋 n) ×
      SetBasedNet.PgdRun 𝕋 n k =>
    SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc s.2.2.2.2.2.2.found) h ?_
  rintro ⟨x, bx, bl, alpha, mean, sq, run⟩ hs s _
  dsimp only
  split_ifs
  all_goals first
    | exact hs
    | exact SetBasedNet.aux_confirmRows Φ round32 lo hi A b pc _ _ _

omit [SoundFloatArithmetic 𝕋] in
/-- The polish keeps the property. -/
private theorem SetBasedNet.aux_polish (rows : Array (SetBasedNet.PgdRow 𝕋 n))
    (bx : Array (Vector 𝕋 n)) (bl : Array (Option 𝕋)) (run : SetBasedNet.PgdRun 𝕋 n k)
    (h : SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc run.found) : -- --- CONCL ---
    SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc (SetBasedNet.step_polish layers Φ round32
      lo hi A b pc o rows bx bl run).found := by -- --- PROOF ---
  unfold SetBasedNet.step_polish
  dsimp only
  split_ifs
  · exact h
  · exact SetBasedNet.aux_descend layers Φ round32 lo hi A b pc o _ _ _ _ _ _ _ _ h

omit [SoundFloatArithmetic 𝕋] in
/-- A hop keeps the property. -/
private theorem SetBasedNet.aux_hop (hop : ℕ)
    (st : Array (Vector 𝕋 n) × Array (Option 𝕋) × Array (SetBasedNet.PgdRow 𝕋 n) ×
      SetBasedNet.PgdRun 𝕋 n k)
    (h : SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc st.2.2.2.found) : -- --- CONCL ---
    SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc (SetBasedNet.step_hop layers Φ round32
      lo hi A b pc o draws hop st).2.2.2.found := by -- --- PROOF ---
  obtain ⟨bx, bl, rows, run⟩ := st
  unfold SetBasedNet.step_hop SetBasedNet.step_draw
  dsimp only
  -- the draw leaves `found`, the descent and the polish keep it
  split_ifs
  all_goals first
    | exact h
    | exact SetBasedNet.aux_descend layers Φ round32 lo hi A b pc o _ _ _ _ _ _ _ _ h
    | exact SetBasedNet.aux_polish layers Φ round32 lo hi A b pc o _ _ _ _
        (SetBasedNet.aux_descend layers Φ round32 lo hi A b pc o _ _ _ _ _ _ _ _ h)

omit [SoundFloatArithmetic 𝕋] in
/-- A round keeps the property. -/
private theorem SetBasedNet.aux_round (rows : Array (SetBasedNet.PgdRow 𝕋 n)) (decayed : ℕ → Bool)
    (run : SetBasedNet.PgdRun 𝕋 n k) (round : ℕ)
    (h : SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc run.found) : -- --- CONCL ---
    SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc (SetBasedNet.step_round layers Φ round32
      lo hi A b pc o draws rows decayed run round).found := by -- --- PROOF ---
  unfold SetBasedNet.step_round SetBasedNet.step_draw
  dsimp only
  -- the descent, then the confirm checks of its last points, then the polish and the hops
  split_ifs
  all_goals first
    | exact h
    | exact SetBasedNet.aux_descend layers Φ round32 lo hi A b pc o _ _ _ _ _ _ _ _ h
    | exact SetBasedNet.aux_confirmRows Φ round32 lo hi A b pc _ _ _
    | skip
  all_goals
    refine List.foldlRecOn _ _ (motive := fun s : Array (Vector 𝕋 n) × Array (Option 𝕋) ×
        Array (SetBasedNet.PgdRow 𝕋 n) × SetBasedNet.PgdRun 𝕋 n k =>
      SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc s.2.2.2.found) ?_ fun s hs hop _ =>
        SetBasedNet.aux_hop layers Φ round32 lo hi A b pc o draws hop s hs
    exact SetBasedNet.aux_polish layers Φ round32 lo hi A b pc o _ _ _ _
      (SetBasedNet.aux_confirmRows Φ round32 lo hi A b pc _ _ _)

end


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verifyPgd_sound (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋) (draws : List (Array (Vector 𝕋 n))) : -- --- CONCL ---
    ∀ f ∈ (SetBasedNet.verifyPgd layers Φ round32 lo hi A b pc o draws).found,
      f.2 = Φ f.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
      (∀ i, toReal (l i) ≤ toReal (f.1 i) ∧ toReal (f.1 i) ≤ toReal (u i)) ∧
      ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) * toReal (f.2 j) ≤
        toReal (b p r) := by -- --- PROOF ---
  have h : SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc
      (SetBasedNet.verifyPgd layers Φ round32 lo hi A b pc o draws).found := by
    unfold SetBasedNet.verifyPgd
    dsimp only
    split_ifs
    · exact SetBasedNet.aux_confirmRows Φ round32 lo hi A b pc _ _ _
    · refine List.foldlRecOn _ _ (motive := fun r : SetBasedNet.PgdRun 𝕋 n k =>
        SetBasedNet.aux_Confirmed Φ round32 lo hi A b pc r.found)
        (by simp [SetBasedNet.aux_Confirmed]) fun r hr round _ =>
          SetBasedNet.aux_round layers Φ round32 lo hi A b pc o draws _ _ r round hr
  -- what the confirm check returns holds
  intro f hf
  obtain ⟨x, hx⟩ := h f hf
  exact SetBasedNet.confirm_sound (K := fun _ => K) Φ round32 lo hi A b pc x f hx

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
