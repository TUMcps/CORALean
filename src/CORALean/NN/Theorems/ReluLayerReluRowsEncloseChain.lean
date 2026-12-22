module

public import CORALean.NN.Definitions.SetBasedNetEnclosesSharingRows
public import CORALean.NN.Definitions.ReluLayerHoldsSide
public import CORALean.NN.Operations.ReluLayerReluRows
public import CORALean.NN.Operations.ReluLayerSideRow
public import CORALean.NN.Operations.ReluLayerEncloseChain
public import CORALean.NN.Operations.ReluLayerChainReal
public import CORALean.NN.Theorems.ReluLayerEncloseLayerContainsAt
public import CORALean.NN.Theorems.ReluLayerEncloseLayerGenerators

@[expose] public section

/-!
# The rows of a chain's neurons hold at the weights of its enclosure

An input of the set `X` at weights `β` has its output in `ReluLayer.encloseChain` at weights that
extend `β` and meet every row of `ReluLayer.reluRows`, constraints of [1, Prop. 2]: layer by layer,
the sets before and after a ReLU hold the neurons' values at the same weights, and a ReLU's output
is at least zero and at least its input. An input on the sides `τ` of neurons meets the rows
`ReluLayer.sideRow` of these as well.

## Inputs
* `n` – the inputs
* `L` – the layers
* `s` – the neurons whose errors get a generator
* `neurons` – the neurons with rows
* `τ` – sides of neurons

## Hypotheses
* none

## Conclusion
* the enclosure shares the input's weights, and the rows hold at them

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of an array built entry by entry, summed over the first `m` naturals. -/
private theorem ReluLayer.aux_sumOfFn {m : ℕ} (f : Fin m → 𝕋) (β : ℕ → ℝ) :
    ∑ g ∈ Finset.range m, toReal ((Array.ofFn f).getD g zero) * β g =
      ∑ g : Fin m, toReal (f g) * β g := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Array.getD_eq_getD_getElem?]

/-- The rows of a neuron hold where the sets before and after its ReLU hold its values. -/
private theorem ReluLayer.aux_neuronRows {m : ℕ} (V Y : Zonotope (Vec 𝕋 m)) (i : Fin m)
    {β : ℕ → ℝ} (hβ : ∀ j, |β j| ≤ 1) {v y : Vec ℝ m} (hh : V.h ≤ Y.h)
    (hV : V.ContainsAt (fun j => β j.1) v) (hY : Y.ContainsAt (fun j => β j.1) y)
    (h0 : 0 ≤ y i) (h1 : v i ≤ y i) : -- --- CONCL ---
    SetBasedNet.RowsHoldAt (ReluLayer.step_neuronRows V Y i) Y.h β := by -- --- PROOF ---
  obtain ⟨-, eV, heV, hv⟩ := hV
  obtain ⟨-, eY, heY, hy⟩ := hY
  have hvi := hv i
  have hyi := hy i
  have hs : eY i ≤ toReal (Y.I_error.sup i) := (heY i).2
  have hi : toReal (V.I_error.inf i) ≤ eV i := (heV i).1
  have htop := add_le_addUp (Y.c i) (Y.I_error.sup i)
  -- the input's generators over the factors of the output
  have hG : ∑ g : Fin Y.h, toReal (if h : g.val < V.h then V.G ⟨g.val, h⟩ i else zero) * β g =
      ∑ g : Fin V.h, toReal (V.G g i) * β g := by
    -- the summands as functions of a natural number
    let F : ℕ → ℝ := fun g => (if h : g < V.h then toReal (V.G ⟨g, h⟩ i) else 0) * β g
    have h₁ : ∀ g : Fin Y.h,
        toReal (if h : g.val < V.h then V.G ⟨g.val, h⟩ i else zero) * β g = F g := fun g => by
      simp only [F]
      split_ifs <;> simp [toReal_zero]
    have h₂ : ∀ g : Fin V.h, toReal (V.G g i) * β g = F g := fun g => by simp [F]
    rw [Finset.sum_congr rfl fun g _ => h₁ g, Finset.sum_congr rfl fun g _ => h₂ g,
      ← Finset.sum_range, ← Finset.sum_range]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hh) fun g _ hg => ?_).symm
    simp only [F]
    rw [dif_neg (by simpa using hg), zero_mul]
  intro R hR
  simp only [ReluLayer.step_neuronRows, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl
  · -- `-o ≤ 0`
    rw [ReluLayer.aux_sumOfFn]
    simp only [toReal_neg, neg_mul, Finset.sum_neg_distrib]
    linarith
  · -- `v - o ≤ 0`, each coefficient rounded up within its gap
    rw [ReluLayer.aux_sumOfFn]
    dsimp only
    set w : Fin Y.h → 𝕋 := fun g => if h : g.val < V.h then V.G ⟨g.val, h⟩ i else zero
    have hgap : ∑ g, toReal (addUp (neg (Y.G g i)) (w g)) * β g ≤
        ∑ g, (-toReal (Y.G g i) + toReal (w g)) * β g +
          ∑ g, toReal (subUp (addUp (neg (Y.G g i)) (w g)) (addDown (neg (Y.G g i)) (w g))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g _ => ?_
      have hu := add_le_addUp (neg (Y.G g i)) (w g)
      have hd := addDown_le_add (neg (Y.G g i)) (w g)
      have hs := sub_le_subUp (addUp (neg (Y.G g i)) (w g)) (addDown (neg (Y.G g i)) (w g))
      rw [toReal_neg] at hu hd
      have hb := abs_le.mp (hβ g)
      nlinarith
    simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hgap
    rw [hG] at hgap
    -- the offset pays for the gaps and both error boxes
    have hsum := sum_le_sumUp fun g => subUp (addUp (neg (Y.G g i)) (w g))
      (addDown (neg (Y.G g i)) (w g))
    have h2 := addDown_le_add (V.c i) (V.I_error.inf i)
    have h3 := sub_le_subUp (addUp (Y.c i) (Y.I_error.sup i))
      (addDown (V.c i) (V.I_error.inf i))
    have h4 := add_le_addUp (subUp (addUp (Y.c i) (Y.I_error.sup i))
      (addDown (V.c i) (V.I_error.inf i)))
        (sumUp fun g => subUp (addUp (neg (Y.G g i)) (w g)) (addDown (neg (Y.G g i)) (w g)))
    linarith

/-- The row of a side of a neuron holds where the set before its ReLU holds its value. -/
private theorem ReluLayer.aux_sideRow {m : ℕ} (V : Zonotope (Vec 𝕋 m)) (i : Fin m) (s : Bool)
    {β : ℕ → ℝ} {v : Vec ℝ m} (hV : V.ContainsAt (fun j => β j.1) v)
    (h : if s then 0 ≤ v i else v i ≤ 0) : -- --- CONCL ---
    SetBasedNet.RowsHoldAt [if s then (Array.ofFn fun g => neg (V.G g i),
        addUp (V.c i) (V.I_error.sup i))
      else (Array.ofFn fun g => V.G g i, subUp (subUp zero (V.c i)) (V.I_error.inf i))] V.h
      β := by -- --- PROOF ---
  obtain ⟨-, e, he, hv⟩ := hV
  have hvi := hv i
  have hs : e i ≤ toReal (V.I_error.sup i) := (he i).2
  have hi : toReal (V.I_error.inf i) ≤ e i := (he i).1
  intro R hR
  rw [List.mem_singleton] at hR
  subst hR
  cases s
  · -- at most zero: `G β = v - c - e`
    simp only [Bool.false_eq_true, if_false] at h ⊢
    rw [ReluLayer.aux_sumOfFn]
    have h1 := sub_le_subUp (zero : 𝕋) (V.c i)
    have h2 := sub_le_subUp (subUp zero (V.c i)) (V.I_error.inf i)
    rw [toReal_zero] at h1
    linarith
  · -- at least zero
    simp only [if_true] at h ⊢
    rw [ReluLayer.aux_sumOfFn]
    simp only [toReal_neg, neg_mul, Finset.sum_neg_distrib]
    linarith [add_le_addUp (V.c i) (V.I_error.sup i)]

/-- Rows of at most `m` columns hold at more factors whose weights extend the first `m`. -/
private theorem ReluLayer.aux_extend {rows : List (Array 𝕋 × 𝕋)} {m m' : ℕ} {β β' : ℕ → ℝ}
    (h : SetBasedNet.RowsHoldAt rows m β) (hs : ∀ R ∈ rows, R.1.size ≤ m) (hm : m ≤ m')
    (hβ : ∀ j < m, β' j = β j) : -- --- CONCL ---
    SetBasedNet.RowsHoldAt rows m' β' := by -- --- PROOF ---
  intro R hR
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range d) fun g _ => ?_, add_zero]
  · rw [Finset.sum_congr rfl fun g hg => by rw [hβ g (Finset.mem_range.mp hg)]]
    exact h R hR
  · rw [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none ((hs R hR).trans (Nat.le_add_right _ _)), Option.getD_none,
      toReal_zero, zero_mul]

/-- A cast of the output's dimension keeps the enclosure and its rows. -/
private theorem ReluLayer.aux_castRows {n d d' : ℕ} {D : Vec ℝ n → Prop}
    {E : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 d)} {f : Vec ℝ n → Vec ℝ d}
    {rows : Zonotope (Vec 𝕋 n) → List (Array 𝕋 × 𝕋)}
    (hE : SetBasedNet.EnclosesSharingRows D E rows f) (e : d = d')
    (h₁ : Zonotope (Vec 𝕋 d) = Zonotope (Vec 𝕋 d')) (h₂ : Vec ℝ d = Vec ℝ d') : -- --- CONCL ---
    SetBasedNet.EnclosesSharingRows D (fun Z => cast h₁ (E Z)) rows
      (fun x => cast h₂ (f x)) := by -- --- PROOF ---
  subst e
  exact hE


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.reluRows_encloseChain (n : ℕ) (L : List (ReluLayer 𝕋))
    (s : List (GraphSlots 𝕋)) (neurons : List (ℕ × ℕ))
    (τ : List SetBasedNet.Side) : -- --- CONCL ---
    SetBasedNet.EnclosesSharingRows (fun z => ∀ a ∈ τ, ReluLayer.HoldsSide n L a z)
      (ReluLayer.encloseChain n L s [])
      (fun Z => ReluLayer.reluRows n L s neurons Z ++ τ.map (ReluLayer.sideRow n L s Z))
      (ReluLayer.chainReal n L) := by -- --- PROOF ---
  -- a zero row holds
  have hzero : ∀ N (β : ℕ → ℝ), ∑ g ∈ Finset.range N, toReal ((#[] : Array 𝕋).getD g zero) * β g ≤
      toReal (zero : 𝕋) := fun N β => by simp [toReal_zero]
  induction L generalizing n s neurons τ with
  | nil =>
    intro X β z hβ hz _
    refine ⟨le_rfl, β, hβ, fun _ _ => rfl, hz, fun R hR => ?_⟩
    simp only [ReluLayer.reluRows, List.nil_append, List.mem_map] at hR
    obtain ⟨a, -, rfl⟩ := hR
    rw [ReluLayer.sideRow]
    exact hzero _ _
  | cons L rest ih =>
    by_cases h : L.c = n
    · -- the layer, then the rest from its outputs on
      subst h
      have e₁ : ReluLayer.encloseChain L.c (L :: rest) s [] = fun Z =>
          cast (by rw [ReluLayer.outDim, if_pos rfl]) (ReluLayer.encloseChain L.m rest
            (if L.relu then s.tail else s) [] (L.encloseLayer (s.headD .all) #[] Z)) := by
        funext Z
        rw [ReluLayer.encloseChain, dif_pos rfl]
        simp
      have e₂ : ReluLayer.chainReal L.c (L :: rest) = fun x =>
          cast (by rw [ReluLayer.outDim, if_pos rfl]) (ReluLayer.chainReal L.m rest
            (if L.relu then fun i =>
              Real.reluUnless (L.pass i) (∑ j, toReal (L.W i j) * x j + toReal (L.b i))
              else fun i => ∑ j, toReal (L.W i j) * x j + toReal (L.b i))) := by
        funext x
        rw [ReluLayer.chainReal, dif_pos rfl]
      rw [e₁, e₂]
      refine ReluLayer.aux_castRows ?_ (by rw [ReluLayer.outDim, if_pos rfl]) _ _
      -- the weights after the layer, then after the rest
      intro X β z hβ hz hD
      -- the sides at the layer's own neurons, and those of the layers after it
      have hside : ∀ a ∈ τ, _ := fun a ha => by
        have := hD a ha
        rw [ReluLayer.HoldsSide, dif_pos rfl] at this
        exact this
      -- those of the layers after it hold at the layer's output
      have hrest : ∀ a ∈ (if L.relu then τ.filterMap fun a => if a.1 = 0 then none else
            some (a.1 - 1, a.2) else τ), ReluLayer.HoldsSide L.m rest a (if L.relu then fun i =>
              Real.reluUnless (L.pass i) (∑ j, toReal (L.W i j) * z j + toReal (L.b i))
            else fun i => ∑ j, toReal (L.W i j) * z j + toReal (L.b i)) := fun a ha => by
        split_ifs at ha hside ⊢ with hr
        · obtain ⟨b, hb, hs⟩ := List.mem_filterMap.mp ha
          simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hs
          obtain ⟨hl, rfl⟩ := hs
          have := hside b hb
          rwa [if_neg hl] at this
        · exact hside a ha
      obtain ⟨hh, β₁, hβ₁, hag, hmem⟩ := L.encloseLayer_containsAt (s.headD .all) #[] X hβ hz
      have hnext := ih L.m (if L.relu then s.tail else s)
        (if L.relu then neurons.filterMap fun (l, i) => if l = 0 then none else some (l - 1, i)
          else neurons)
        (if L.relu then τ.filterMap fun a => if a.1 = 0 then none else some (a.1 - 1, a.2) else τ)
        _ β₁ _ hβ₁ hmem hrest
      obtain ⟨hh', β', hβ', hag', hmem', hrow⟩ := hnext
      refine ⟨hh.trans hh', β', hβ', fun j hj => by rw [hag' j (lt_of_lt_of_le hj hh), hag j hj],
        hmem', ?_⟩
      -- the set before the ReLU holds its inputs at the same weights
      obtain ⟨-, β₂, -, hag₂, hpre⟩ :=
        ({ L with relu := false } : ReluLayer 𝕋).encloseLayer_containsAt .all #[] X hβ hz
      have hg := ({ L with relu := false } : ReluLayer 𝕋).encloseLayer_linear_h .all #[] X rfl
      have hpre' : (({ L with relu := false } : ReluLayer 𝕋).encloseLayer .all #[]
          X).ContainsAt (fun j => β₁ j.1)
          fun i => ∑ j, toReal (L.W i j) * z j + toReal (L.b i) := by
        have : (fun j : Fin (({ L with relu := false } : ReluLayer 𝕋).encloseLayer .all #[]
            X).h => β₁ j.1) = fun j => β₂ j.1 := by
          funext j
          have hj : j.1 < X.h := hg ▸ j.2
          rw [hag j.1 hj, hag₂ j.1 hj]
        rw [this]
        simpa using hpre
      -- a row of the list
      intro R hR
      rcases List.mem_append.mp hR with hR | hR
      swap
      · -- the row of a side
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hR
        rw [ReluLayer.sideRow, dif_pos rfl]
        dsimp only
        have ha' := hside a ha
        cases hr : L.relu
        · simp only [hr, Bool.false_and, Bool.false_eq_true, if_false] at hrow ⊢
          exact hrow _ (List.mem_append_right _ (List.mem_map_of_mem ha))
        simp only [hr, if_true, Bool.true_and, decide_eq_true_eq] at hrow ha' ⊢
        by_cases hl : a.1 = 0
        · -- the layer's own neuron, if it is there and not carried on
          rw [if_pos hl] at ha' ⊢
          by_cases hi : a.2.1 < L.m
          swap
          · rw [dif_neg hi]
            exact hzero _ _
          rw [dif_pos hi]
          by_cases hpass : L.pass ⟨a.2.1, hi⟩ = true
          · rw [if_pos hpass]
            exact hzero _ _
          · -- its row at the weights of the layer's input, then of the chain
            rw [if_neg hpass]
            have hhold := ReluLayer.aux_sideRow _ ⟨a.2.1, hi⟩ a.2.2 hpre'
              (ha' hi (by simpa using hpass))
            simp only [hr, if_true] at hh' hag'
            refine ReluLayer.aux_extend hhold (fun R hR => ?_) ((hg.le.trans hh).trans hh')
              (fun j hj => hag' j (lt_of_lt_of_le hj (hg.le.trans hh))) _
              (List.mem_singleton_self _)
            rw [List.mem_singleton] at hR
            subst hR
            split_ifs <;> simp
        · rw [if_neg hl]
          exact hrow _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filterMap.mpr
            ⟨a, ha, by rw [if_neg hl]⟩, rfl⟩))
      rw [ReluLayer.reluRows] at hR
      by_cases hem : neurons.isEmpty = true
      · simp [hem] at hR
      rw [if_neg hem, dif_pos rfl] at hR
      dsimp only at hR
      cases hr : L.relu
      · -- a linear layer adds no rows
        simp only [hr, Bool.false_eq_true, if_false] at hR hrow
        exact hrow R (List.mem_append_left _ hR)
      simp only [hr, if_true] at hR hrow hmem
      rcases List.mem_append.mp hR with hR | hR
      · -- a row of this layer
        obtain ⟨⟨l, i⟩, -, hR⟩ := List.mem_flatMap.mp hR
        dsimp only at hR
        split_ifs at hR with hi hpass
        · simp at hR
        · -- both rows of the neuron, at the weights of the whole chain
          have hhold := ReluLayer.aux_neuronRows _ _ ⟨i, hi.2⟩ hβ₁ (hg.le.trans hh) hpre' hmem
            (by simp [Real.reluUnless, hpass, Real.relu])
            (by simp [Real.reluUnless, hpass, Real.relu])
          simp only [hr, if_true] at hh' hmem' hag' ⊢
          refine ReluLayer.aux_extend hhold (fun R hR => ?_) hh' hag' R hR
          simp only [ReluLayer.step_neuronRows, List.mem_cons, List.not_mem_nil, or_false] at hR
          rcases hR with rfl | rfl <;> simp
        · simp at hR
      · exact hrow R (List.mem_append_left _ hR)
    · -- a layer that does not fit ends the chain
      have e₁ : ReluLayer.encloseChain n (L :: rest) s [] =
          fun Z => cast (by rw [ReluLayer.outDim, if_neg h]) Z := by
        funext Z
        rw [ReluLayer.encloseChain, dif_neg h]
      have e₂ : ReluLayer.chainReal n (L :: rest) =
          fun x => cast (by rw [ReluLayer.outDim, if_neg h]) x := by
        funext x
        rw [ReluLayer.chainReal, dif_neg h]
      rw [e₁, e₂]
      refine ReluLayer.aux_castRows (fun X β z hβ hz _ => ⟨le_rfl, β, hβ, fun _ _ => rfl, hz, ?_⟩)
        (by rw [ReluLayer.outDim, if_neg h]) _ _
      intro R hR
      rcases List.mem_append.mp hR with hR | hR
      · rw [ReluLayer.reluRows] at hR
        simp [h] at hR
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hR
        rw [ReluLayer.sideRow, dif_neg h]
        exact hzero _ _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
