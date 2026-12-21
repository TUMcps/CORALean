module

public import CORALean.NN.Operations.VerifyPgdFloat
public import CORALean.Global.Float.FoldlDotUp

@[expose] public section

/-!
# What a point the float attacks report satisfies

`SetBasedNet.verifyPgd` reports a point `x` (and `y`) only through its confirm check, so the report
is a candidate whose check holds exactly, not rounded: `x` lies in the box of a case `c` (its ends
as `round32` gives them, the ends themselves for binary32 boxes), `y` is the network function `Φ` at
`x`, and `y` lies in a polytope of case `c`, every row `A_r y ≤ b_r` holding in the reals, since the
check sums each row from the left with every step rounded up. Nothing is said of the real network:
`Φ` is the float function the caller passes (the oracle's binary64 point evaluation), so a real
counterexample needs `Φ x` enclosed, which the attack does not compute.

## Inputs
* `layers` – the chain's rows, for the gradient
* `Φ` – the network's function
* `round32` – rounding to binary32
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `A` – rows of the unsafe polytopes, `P` polytopes of `K` rows
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `draws` – the uniform draws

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

/-- A property every step keeps holds of a left fold. -/
private theorem SetBasedNet.aux_foldl_inv {α β : Type} (Q : α → Prop) (f : α → β → α)
    (hf : ∀ a c, Q a → Q (f a c)) (l : List β) (a : α) (ha : Q a) :
    Q (l.foldl f a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons c l ih => exact ih _ (hf a c ha)

/-- The confirm check of one point certifies what it returns. -/
private theorem SetBasedNet.aux_confirmPoint (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (x : Vector 𝕋 n) (f : Vec 𝕋 n × Vec 𝕋 k)
    (h : SetBasedNet.step_confirmPoint Φ round32 lo hi A b pc x = some f) : -- --- CONCL ---
    SetBasedNet.aux_Conf Φ round32 lo hi A b pc f := by -- --- PROOF ---
  simp only [SetBasedNet.step_confirmPoint] at h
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

/-- The confirm checks of the rows certify what they return. -/
private theorem SetBasedNet.aux_confirmRows (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (m : ℕ) (xs : Array (Vector 𝕋 n)) (loss : Array (Option 𝕋)) (f : Vec 𝕋 n × Vec 𝕋 k)
    (h : (SetBasedNet.step_confirmRows Φ round32 lo hi A b pc m xs loss).1 =
      some f) : -- --- CONCL ---
    SetBasedNet.aux_Conf Φ round32 lo hi A b pc f := by -- --- PROOF ---
  simp only [SetBasedNet.step_confirmRows] at h
  revert f h
  refine SetBasedNet.aux_foldl_inv (fun st : Option (Vec 𝕋 n × Vec 𝕋 k) × ℕ =>
    ∀ f, st.1 = some f → SetBasedNet.aux_Conf Φ round32 lo hi A b pc f) _ ?_ _ _
    (fun f h => by cases h)
  rintro ⟨found, checks⟩ i hst f hf
  split at hf
  · exact SetBasedNet.aux_confirmPoint Φ round32 lo hi A b pc _ f hf
  · exact hst f hf

/-- A run reports only confirmed points. -/
private def SetBasedNet.aux_Good (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (run : SetBasedNet.PgdRun 𝕋 n k) : Prop :=
  ∀ f, run.found = some f → SetBasedNet.aux_Conf Φ round32 lo hi A b pc f

/-- A descent keeps a run reporting only confirmed points. -/
private theorem SetBasedNet.aux_descend (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋) (rows : Array (SetBasedNet.PgdRow 𝕋 n)) (decayed : ℕ → Bool)
    (adam : Bool) (steps : ℕ) (x bx : Array (Vector 𝕋 n)) (bl : Array (Option 𝕋))
    (run : SetBasedNet.PgdRun 𝕋 n k)
    (hrun : SetBasedNet.aux_Good Φ round32 lo hi A b pc run) : -- --- CONCL ---
    SetBasedNet.aux_Good Φ round32 lo hi A b pc (SetBasedNet.step_descend layers Φ round32 lo hi
      A b pc o rows decayed adam steps x bx bl run).2.2.2 := by -- --- PROOF ---
  unfold SetBasedNet.step_descend
  dsimp only
  set st := List.foldl _ _ (List.range steps) with hst
  have key : SetBasedNet.aux_Good Φ round32 lo hi A b pc st.2.2.2.2.2.2 := by
    rw [hst]
    refine SetBasedNet.aux_foldl_inv (fun st : Array (Vector 𝕋 n) × Array (Vector 𝕋 n) ×
      Array (Option 𝕋) × Array (Vector 𝕋 n) × Array (Vector 𝕋 n) × Array (Vector 𝕋 n) ×
      SetBasedNet.PgdRun 𝕋 n k => SetBasedNet.aux_Good Φ round32 lo hi A b pc st.2.2.2.2.2.2) _
      ?_ _ _ hrun
    intro a c ha
    split
    · exact ha
    · intro f hf
      exact SetBasedNet.aux_confirmRows Φ round32 lo hi A b pc _ _ _ f hf
  exact key

/-- The polish keeps a run reporting only confirmed points. -/
private theorem SetBasedNet.aux_polish (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋)
    (rows : Array (SetBasedNet.PgdRow 𝕋 n)) (bx : Array (Vector 𝕋 n)) (bl : Array (Option 𝕋))
    (run : SetBasedNet.PgdRun 𝕋 n k)
    (hrun : SetBasedNet.aux_Good Φ round32 lo hi A b pc run) : -- --- CONCL ---
    SetBasedNet.aux_Good Φ round32 lo hi A b pc
      (SetBasedNet.step_polish layers Φ round32 lo hi A b pc o rows bx bl
        run) := by -- --- PROOF ---
  unfold SetBasedNet.step_polish
  dsimp only
  split
  · exact hrun
  · exact SetBasedNet.aux_descend layers Φ round32 lo hi A b pc o _ _ _ _ _ _ _ _ hrun

/-- A hop keeps a run reporting only confirmed points. -/
private theorem SetBasedNet.aux_hop (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋)
    (draws : List (Array (Vector 𝕋 n))) (hop : ℕ)
    (st : Array (Vector 𝕋 n) × Array (Option 𝕋) × Array (SetBasedNet.PgdRow 𝕋 n) ×
      SetBasedNet.PgdRun 𝕋 n k)
    (hst : SetBasedNet.aux_Good Φ round32 lo hi A b pc st.2.2.2) : -- --- CONCL ---
    SetBasedNet.aux_Good Φ round32 lo hi A b pc
      (SetBasedNet.step_hop layers Φ round32 lo hi A b pc o draws hop
        st).2.2.2 := by -- --- PROOF ---
  obtain ⟨bx, bl, rows, run⟩ := st
  unfold SetBasedNet.step_hop SetBasedNet.step_draw
  dsimp only
  have hd := SetBasedNet.aux_descend layers Φ round32 lo hi A b pc o
    (SetBasedNet.step_pick rows ((SetBasedNet.step_order bl).take (min o.hopKeep rows.size)))
    (fun _ => false) false o.hopSteps
  repeat' split
  all_goals
    dsimp only
    first
      | exact hst
      | exact hd _ _ _ _ hst
      | exact SetBasedNet.aux_polish layers Φ round32 lo hi A b pc o _ _ _ _ (hd _ _ _ _ hst)

/-- A round keeps a run reporting only confirmed points. -/
private theorem SetBasedNet.aux_round (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋)
    (draws : List (Array (Vector 𝕋 n))) (rows : Array (SetBasedNet.PgdRow 𝕋 n))
    (decayed : ℕ → Bool) (run : SetBasedNet.PgdRun 𝕋 n k)
    (hrun : SetBasedNet.aux_Good Φ round32 lo hi A b pc run) (round : ℕ) : -- --- CONCL ---
    SetBasedNet.aux_Good Φ round32 lo hi A b pc
      (SetBasedNet.step_round layers Φ round32 lo hi A b pc o draws rows decayed run
        round) := by -- --- PROOF ---
  unfold SetBasedNet.step_round SetBasedNet.step_draw
  dsimp only
  have hd := SetBasedNet.aux_descend layers Φ round32 lo hi A b pc o rows decayed false o.steps
  have hc : ∀ (m : ℕ) (xs : Array (Vector 𝕋 n)) (loss : Array (Option 𝕋)),
      SetBasedNet.aux_Good Φ round32 lo hi A b pc ⟨(SetBasedNet.step_confirmRows Φ round32 lo hi
        A b pc m xs loss).1, 0, 0, 0, [], 0⟩ :=
    fun m xs loss f hf => SetBasedNet.aux_confirmRows Φ round32 lo hi A b pc m xs loss f hf
  repeat' split
  all_goals
    try dsimp only
    first
      | exact hrun
      | exact hd _ _ _ _ hrun
      | exact hc _ _ _
      | refine SetBasedNet.aux_foldl_inv (fun st : Array (Vector 𝕋 n) × Array (Option 𝕋) ×
          Array (SetBasedNet.PgdRow 𝕋 n) × SetBasedNet.PgdRun 𝕋 n k =>
          SetBasedNet.aux_Good Φ round32 lo hi A b pc st.2.2.2) _
          (fun st hop h => SetBasedNet.aux_hop layers Φ round32 lo hi A b pc o draws hop st h) _ _
          (SetBasedNet.aux_polish layers Φ round32 lo hi A b pc o _ _ _ _ (hc _ _ _))


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verifyPgd_found (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋) (draws : List (Array (Vector 𝕋 n))) : -- --- CONCL ---
    ∀ xy ∈ (SetBasedNet.verifyPgd layers Φ round32 lo hi A b pc o draws).found,
      xy.2 = Φ xy.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
        (∀ i, toReal (round32 (l i)) ≤ toReal (xy.1 i) ∧
          toReal (xy.1 i) ≤ toReal (round32 (u i))) ∧
        ∃ p, pc p = c ∧
          ∀ r, ∑ j, toReal (A p r j) * toReal (xy.2 j) ≤ toReal (b p r) := by -- --- PROOF ---
  -- every run the attacks build reports only confirmed points
  suffices hG : SetBasedNet.aux_Good Φ round32 lo hi A b pc
      (SetBasedNet.verifyPgd layers Φ round32 lo hi A b pc o draws) from fun xy hxy => hG xy hxy
  unfold SetBasedNet.verifyPgd
  dsimp only
  split
  · exact fun f hf => SetBasedNet.aux_confirmRows Φ round32 lo hi A b pc _ _ _ f hf
  · exact SetBasedNet.aux_foldl_inv (SetBasedNet.aux_Good Φ round32 lo hi A b pc) _
      (fun run round h => SetBasedNet.aux_round layers Φ round32 lo hi A b pc o draws _ _ run h
        round) _ _ (fun f hf => by cases hf)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
