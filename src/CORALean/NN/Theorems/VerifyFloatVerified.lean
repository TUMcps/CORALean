module

public import CORALean.NN.Theorems.VerifyFloatChildrenCover
public import CORALean.NN.Theorems.SetBasedNetRowLowerBoundsLe
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii

@[expose] public section

/-!
# `SetBasedNet.verify`'s `VERIFIED` is sound at a sound dtype

At a sound dtype, a `VERIFIED` run of [1, Alg. 1] leaves no input of a case's box whose output lies
in a polytope of that case, up to the margin: some row of every such polytope is above it. The
invariant of the branch and bound is that every box in the queue is safe. A box of a batch is safe
when its children are: an input of it with a bad output keeps its polytope open, since the lower
bound (8) is at most the row at every output of the set (`rowLowerBounds_le`), so the check
falsifies nothing it did not confirm and one child holds the input
(`SetBasedNet.verify_children_cover`), on the sides of split neurons that it remembers. The queue
runs empty only when every box left it in a batch.

## Inputs
* `E` – the network's output zonotopes and the input generators
* `H` – which inputs are on a side of a neuron
* `f` – the real network
* `bounding` – the bounding of the check
* `pc` – the case of each polytope
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `o` – the options
* `Φ` – the network over floats, for the candidates
* `round32` – the rounding to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `c` – a case
* `l` – its box's lower end
* `u` – its box's upper end
* `z` – an input in the box
* `p` – a polytope of case `c`

## Hypotheses
* `hE` – the zonotopes enclose `f` on the sides they are given, sharing the input's weights, and
  one side of a neuron holds at any input
* `hB` – the bounding excludes no polytope that `f` reaches
* `hv` – the run is `VERIFIED`
* `hl` – `l` is case `c`'s lower end
* `hu` – `u` is its upper end
* `hz` – `z` lies in the box `[l, u]`
* `hpc` – `p` is of case `c`

## Conclusion
* a row of `p` is above the margin at `f z`

## References
* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem SetBasedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- The safety of a box `(x, r)` of case `c`: every input in it on its sides has, for each polytope
of case `c`, a row above the margin at its output. -/
private def SetBasedNet.aux_Safe (H : SetBasedNet.Side → Vec ℝ n → Prop) (f : Vec ℝ n → Vec ℝ k)
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (margin : 𝕋)
    (B : Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side) : Prop :=
  ∀ z : Vec ℝ n, (∀ j, |z j - toReal (B.1.get j)| ≤ toReal (B.2.1.get j)) →
    (∀ a ∈ B.2.2.2, H a z) → ∀ p, pc p = B.2.2.1 →
      ∃ i, toReal margin < ∑ j, toReal (A p i j) * f z j - toReal (b p i)

/-- An entry read as `false`, the default `true`, is in the list. -/
private theorem SetBasedNet.aux_memFalse {l : List Bool} {i : ℕ}
    (h : l.getD i true = false) : -- --- CONCL ---
    false ∈ l := by -- --- PROOF ---
  rw [List.getD_eq_getElem?_getD] at h
  cases hi : l[i]? with
  | none => rw [hi] at h; exact absurd h (by simp)
  | some v =>
    rw [hi, Option.getD_some] at h
    subst h
    exact List.mem_of_getElem? hi

/-- The boxes of a batch with the lower bounds computed from them are the batch mapped. -/
private theorem SetBasedNet.aux_zipLower {α β γ γ' δ ε : Type} (l : List (α × β × γ × γ'))
    (F : α × β × γ × γ' → δ) (G : δ → ε) :
    (l.zip ((l.map F).map G)).map (fun x => (x.1.1, x.1.2.1, x.1.2.2.1, x.2,
      x.1.2.2.2)) = l.map fun B => (B.1, B.2.1, B.2.2.1, G (F B), B.2.2.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- What is related to a batch, box by box, stays with its box. -/
private theorem SetBasedNet.aux_zipMem {α γ δ : Type} {R : δ → γ → Prop} (g : α → δ)
    {l : List α} {T : List γ} (h : List.Forall₂ R (l.map g) T) {a : α}
    (ha : a ∈ l) : -- --- CONCL ---
    ∃ t, (a, t) ∈ l.zip T ∧ R (g a) t := by -- --- PROOF ---
  induction l generalizing T with
  | nil => simp at ha
  | cons a' l ih =>
    rw [List.map_cons, List.forall₂_cons_left_iff] at h
    obtain ⟨t, T', h1, h2, rfl⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨t, List.mem_cons_self, h1⟩
    · obtain ⟨t, ht, hr⟩ := ih h2 ha
      exact ⟨t, List.mem_cons_of_mem _ ht, hr⟩

/-- A batch whose run confirms nothing is safe when its children are. -/
private theorem SetBasedNet.aux_batch {E : SetBasedNet.Enclosures 𝕋 n k}
    {H : SetBasedNet.Side → Vec ℝ n → Prop} {f : Vec ℝ n → Vec ℝ k} (hE : E.Encloses H f)
    {bounding : SetBasedNet.Bounding 𝕋 n} {pc : Fin P → ℕ} {A : Fin P → Mat 𝕋 K k}
    {b : Fin P → Vec 𝕋 K} {o : SetBasedNet.VerifyOptions 𝕋}
    (hB : bounding.KeepsReached H f A b pc o.margin)
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (it : ℕ) (batch : List (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side))
    (hfound : (SetBasedNet.step_batch E bounding Φ round32 lo hi A b pc o it batch).1 = none)
    (hkids : ∀ B ∈ (SetBasedNet.step_batch E bounding Φ round32 lo hi A b pc o it batch).2.1,
      SetBasedNet.aux_Safe H f A b pc o.margin B) : -- --- CONCL ---
    ∀ B ∈ batch, SetBasedNet.aux_Safe H f A b pc o.margin B := by -- --- PROOF ---
  obtain ⟨R, hR⟩ : ∃ R, R =
      SetBasedNet.step_batch E bounding Φ round32 lo hi A b pc o it batch :=
    ⟨_, rfl⟩
  rw [← hR] at hfound hkids
  unfold SetBasedNet.step_batch at hR
  simp only at hR
  -- the zonotope's lower bounds hold on every box, so the bounding is sound on the batch
  let F := fun B : Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side =>
    (E.enclose B.2.2.2 (Zonotope.ofRadii E.gens B.1 B.2.1)).materialise
  have hall := hB (batch.map fun B => (B.1, B.2.1, B.2.2.1,
    SetBasedNet.rowLowerBounds A b (F B), B.2.2.2)) fun S hS => by
      obtain ⟨B, -, rfl⟩ := List.mem_map.mp hS
      intro z hz hσ p i
      obtain ⟨β, hβ, hX⟩ := Zonotope.containsAt_ofRadii E.gens B.1 B.2.1 hz
      obtain ⟨-, γ, -, -, hY⟩ := hE.1 _ _ β z hβ hX hσ
      exact SetBasedNet.rowLowerBounds_le A b (F B) p i (γ := fun g => γ g.1)
        (by simp only [F]; rw [Zonotope.materialise_eq]; exact hY)
  rw [SetBasedNet.aux_zipLower] at hR
  classical
  -- an input of a batch set with a bad output keeps its polytope open
  intro B hB' z hz hσ p hpc
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  let gens := E.openGens B.1 B.2.1
  obtain ⟨β, hβ, hX⟩ := Zonotope.containsAt_ofRadii gens B.1 B.2.1 hz
  obtain ⟨⟨lower, e, steps⟩, hmem, hkeep⟩ := SetBasedNet.aux_zipMem _ hall hB'
  have hopen := hkeep z hz hσ p hpc hcon
  -- its position `j` among the open boxes
  have hin := List.mem_map_of_mem (f := fun x :
      (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side) × Array 𝕋 × List Bool ×
        List (Array 𝕋) =>
        (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, (E.openEnclose x.1.1 x.1.2.2.2 (Zonotope.ofRadii
        (E.openGens x.1.1 x.1.2.1) x.1.1 x.1.2.1)).materialise, x.2.2.1))
    (List.mem_filter (p := fun x => x.2.2.1.any (!·)).mpr ⟨hmem, List.any_eq_true.mpr
      ⟨false, SetBasedNet.aux_memFalse hopen, rfl⟩⟩)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hin
  let X := Zonotope.ofRadii gens B.1 B.2.1
  let Y := (E.openEnclose B.1 B.2.2.2 X).materialise
  -- the sides of the split neurons that hold at it, whose rows then do
  let splits := E.splits it j gens B.1 B.2.1 B.2.2.2 Y
  let τ : List SetBasedNet.Side := (splits.flatMap fun
    | .form _ _ => []
    | .neuron l i => [(l, i, false), (l, i, true)]).filter fun a => H a z
  obtain ⟨hh, γ, hγ, hγβ, hY, hrows⟩ := hE.2.2 it j B.1 B.2.2.2 τ _ β z hβ hX fun a ha =>
    (List.mem_append.mp ha).elim (hσ a) fun ha => by simpa using (List.mem_filter.mp ha).2
  have hY' : Y.ContainsAt (fun g => γ g.1) (f z) := by
    simp only [Y]; rw [Zonotope.materialise_eq]; exact hY
  have hrows' : SetBasedNet.RowsHoldAt (E.openRows it j B.1 B.2.2.2 X ++
      τ.map (E.sideRow B.1 B.2.2.2 X)) Y.h γ := by
    simp only [Y]; rw [Zonotope.materialise_eq]; exact hrows
  -- so a child holds it
  have hE' : ∀ σ, SetBasedNet.EnclosesSharing (fun z => ∀ a ∈ σ, H a z) (E.openEnclose B.1 σ) f :=
    fun σ X β z hβ hz hσ =>
      let ⟨h₁, β', h₂, h₃, h₄, _⟩ := hE.2.2 it j B.1 σ [] X β z hβ hz (by simpa using hσ)
      ⟨h₁, β', h₂, h₃, h₄⟩
  obtain ⟨xc, rc, σ', hchild, hcov, hσ'⟩ := SetBasedNet.verify_children_cover o hE' A b gens
    splits (E.openRows it j B.1 B.2.2.2 X) (E.sideRow B.1 B.2.2.2 X) B.1 B.2.1 B.2.2.1 B.2.2.2 Y _
    hσ (fun l i => hE.2.1 l i z) hβ hX (by simp only [Y]; rw [Zonotope.materialise_eq]; exact hh) hγ
    hγβ hY' (fun R hR => hrows' R (List.mem_append_left _ hR)) (fun l i hS s hs R hR => by
      rw [List.mem_singleton] at hR
      subst hR
      refine hrows' _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨_, hS, ?_⟩, by simpa using hs⟩)))
      cases s <;> simp) hopen hcon
  -- which the batch hands on, since it confirms nothing
  split at hR
  · rw [hR] at hfound
    exact absurd hfound (by simp)
  split at hR
  · rw [hR] at hfound
    exact absurd hfound (by simp)
  rw [hR] at hkids
  obtain ⟨i, hi⟩ := hkids (xc, rc, B.2.2.1, σ') (List.mem_filterMap.mpr ⟨some (xc, rc, B.2.2.1, σ'),
    List.mem_flatMap.mpr ⟨(_, j), List.mem_zipIdx_iff_getElem?.mpr hj, hchild⟩, rfl⟩)
    z hcov hσ' p hpc
  linarith [hcon i]

/-- A `VERIFIED` branch and bound from a run not yet verified leaves its queue safe. -/
private theorem SetBasedNet.aux_branch {E : SetBasedNet.Enclosures 𝕋 n k}
    {H : SetBasedNet.Side → Vec ℝ n → Prop} {f : Vec ℝ n → Vec ℝ k} (hE : E.Encloses H f)
    {bounding : SetBasedNet.Bounding 𝕋 n} {pc : Fin P → ℕ} {A : Fin P → Mat 𝕋 K k}
    {b : Fin P → Vec 𝕋 K} {o : SetBasedNet.VerifyOptions 𝕋}
    (hB : bounding.KeepsReached H f A b pc o.margin)
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n)) : -- --- CONCL ---
    ∀ fuel (run : SetBasedNet.VerifyRun 𝕋 n k) Q, run.verified = false →
      (SetBasedNet.step_branch E bounding Φ round32 lo hi A b pc o run fuel
        Q).verified = true →
        ∀ B ∈ Q, SetBasedNet.aux_Safe H f A b pc o.margin B := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero =>
    intro run Q hrun hv
    cases Q with
    | nil => simp
    | cons B Q =>
      simp only [SetBasedNet.step_branch] at hv
      rw [hrun] at hv
      exact absurd hv (by simp)
  | succ fuel ih =>
    intro run Q hrun hv
    cases Q with
    | nil => simp
    | cons B0 Q0 =>
      simp only [SetBasedNet.step_branch] at hv
      -- the batch taken and the boxes kept
      generalize B0 :: Q0 = Q at hv ⊢
      generalize (if o.halfHalf = true then _ else List.range (min o.batch Q.length)) = idx at hv
      generalize hR : SetBasedNet.step_batch E bounding Φ round32 lo hi A b pc o
        run.iterations (List.filterMap (fun x => Q[x]?) idx) = R at hv
      split at hv
      · rw [hrun] at hv
        exact absurd hv (by simp)
      rename_i hfound
      -- the queue after the batch is safe, so the kids, the kept boxes and the batch are
      have hsafe := ih _ _ (by exact hrun) hv
      have hkids : ∀ B ∈ R.2.1, SetBasedNet.aux_Safe H f A b pc o.margin B := fun B hB =>
        hsafe B (by split_ifs <;> exact List.mem_append.mpr (by simp only [hB, true_or, or_true]))
      have hkeep : ∀ B ∈ List.filterMap (fun x => Q[x]?)
          (List.filter (fun x => decide (x ∉ idx)) (List.range Q.length)),
          SetBasedNet.aux_Safe H f A b pc o.margin B := fun B hB =>
        hsafe B (by split_ifs <;> exact List.mem_append.mpr (by simp only [hB, true_or, or_true]))
      have hbatch := SetBasedNet.aux_batch hE hB Φ round32 lo hi _ _ (hR ▸ hfound)
        (hR ▸ hkids)
      intro B hB
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
      by_cases hidx : i ∈ idx
      · exact hbatch _ (List.mem_filterMap.mpr ⟨i, hidx, List.getElem?_eq_getElem hi⟩)
      · exact hkeep _ (List.mem_filterMap.mpr ⟨i, List.mem_filter.mpr
          ⟨List.mem_range.mpr hi, by simpa using hidx⟩, List.getElem?_eq_getElem hi⟩)


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_verified {E : SetBasedNet.Enclosures 𝕋 n k}
    {H : SetBasedNet.Side → Vec ℝ n → Prop} {f : Vec ℝ n → Vec ℝ k} (hE : E.Encloses H f)
    {bounding : SetBasedNet.Bounding 𝕋 n} {pc : Fin P → ℕ} {A : Fin P → Mat 𝕋 K k}
    {b : Fin P → Vec 𝕋 K} {o : SetBasedNet.VerifyOptions 𝕋}
    (hB : bounding.KeepsReached H f A b pc o.margin)
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (hv : (SetBasedNet.verify E bounding Φ round32 lo hi A b pc o).verified = true) {c : ℕ}
    {l u : Vec 𝕋 n} (hl : lo[c]? = some l) (hu : hi[c]? = some u) {z : Vec ℝ n}
    (hz : ∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    ∃ i, toReal o.margin < ∑ j, toReal (A p i j) * f z j - toReal (b p i) := by -- --- PROOF ---
  unfold SetBasedNet.verify at hv
  generalize hroots : List.map _ ((lo.zip hi).zipIdx) = roots at hv
  -- the run is a branch and bound from a run not yet verified, so the roots are safe
  have hbr : ∀ fuel (run : SetBasedNet.VerifyRun 𝕋 n k), run.verified = false →
      (SetBasedNet.step_branch E bounding Φ round32 lo hi A b pc o
        { run with iterations := 0, queuePeak := roots.length } fuel roots).verified = true →
      ∀ B ∈ roots, SetBasedNet.aux_Safe H f A b pc o.margin B :=
    fun fuel run hr h => SetBasedNet.aux_branch hE hB Φ round32 lo hi fuel
      { run with iterations := 0, queuePeak := roots.length } roots hr h
  have hsafe : ∀ B ∈ roots, SetBasedNet.aux_Safe H f A b pc o.margin B := by
    dsimp only at hv
    generalize hfirst : (if (o.attackFirst && o.rootCheckFirst) = true then _ else _) = first
      at hv
    -- the root check's batch, if it verified
    have hF : first.verified = true → ∀ B ∈ roots, SetBasedNet.aux_Safe H f A b pc o.margin B := by
      intro h
      rw [← hfirst] at h
      split_ifs at h
      exact hbr 1 ⟨none, false, [], 0, 0, 0, 0, 0, 0, roots.length⟩ rfl h
    by_cases hd : (first.verified || first.falsified.isSome) = true
    · rw [if_pos hd] at hv
      exact hF hv
    rw [if_neg hd] at hv
    have hfv : first.verified = false := by
      cases h : first.verified
      · rfl
      · rw [h, Bool.true_or] at hd
        exact absurd rfl hd
    -- the attack's verdict is not verified; the branch and bound's is
    split at hv
    · exact absurd (hv.symm.trans hfv) (by simp)
    · split_ifs at hv
      · exact hbr _ _ hfv hv
      · exact hbr _ _ hfv hv
  -- the root of case `c` holds its box
  have hmem : ((l, u), c) ∈ (lo.zip hi).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_zip_eq_some, hl, hu]
  have hroot := hsafe _ (hroots ▸ List.mem_map_of_mem hmem)
  have hb := SetBasedNet.centerBox_holds (Vector.ofFn l) (Vector.ofFn u)
  refine hroot z (fun j => ?_) (by simp) p hpc
  have := hb j
  simp only [SetBasedNet.aux_get_ofFn] at this
  rw [abs_le]
  constructor <;> linarith [(hz j).1, (hz j).2]


end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
