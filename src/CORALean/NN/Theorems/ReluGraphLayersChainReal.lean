module

public import CORALean.NN.Operations.ReluGraphLayers
public import CORALean.NN.Operations.ReluGraphNetwork
public import CORALean.NN.Operations.ReluLayerChainReal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# The layers of a network with skip connections are the network

At every input the list of layers has the output of the network that the graph stands for
(`Real.GraphNet.eval`). So every theorem on a list of layers is one on acyclic graphs with
additions. The entries that a layer holds are those of the outputs still read, each once: a sum over
them is the sum over the output that a map reads.

## Inputs
* `n` – the inputs
* `k` – the outputs
* `G` – the network
* `x` – a point of the input space

## Hypotheses
* none

## Conclusion
* the list has the network's output dimension and, entry by entry, its output at `x`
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

/-- An entry of a vector built entry by entry. -/
private theorem ReluGraph.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- The layers `L` on `n` entries give `y` at `x`. -/
private def ReluGraph.aux_Gives {n k : ℕ} (L : List (ReluLayer 𝕋)) (x : Vec ℝ n)
    (y : Vec ℝ k) : Prop :=
  ∃ h : ReluLayer.outDim n L = k, ∀ i, ReluLayer.chainReal n L x (Fin.cast h.symm i) = y i

/-- The entries may be written otherwise. -/
private theorem ReluGraph.aux_congr {k : ℕ} {S S' : List (ℕ × ℕ)} (hS : S = S')
    {L : List (ReluLayer 𝕋)} {v : ℕ × ℕ → ℝ} {y : Vec ℝ k}
    (h : ReluGraph.aux_Gives L (fun i : Fin S.length => v S[i]) y) :
    ReluGraph.aux_Gives L (fun i : Fin S'.length => v S'[i]) y := by
  subst hS
  exact h

/-- The value of a layer's row at the values `v` of the entries. -/
private noncomputable def ReluGraph.aux_value (S : List (ℕ × ℕ)) (row : ℕ × ℕ → 𝕋) (b : 𝕋)
    (v : ℕ × ℕ → ℝ) : ℝ := (S.map fun e => toReal (row e) * v e).sum + toReal b

/-- A sum over the entries of a list as one over its positions. -/
private theorem ReluGraph.aux_sum (S : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) :
    ∑ j : Fin S.length, f S[j] = (S.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun i h₁ h₂ => by simp)

omit [SoundFloatArithmetic 𝕋] in
/-- The rows of a layer from the entries `S` to `T`. -/
private theorem ReluGraph.aux_weights {S T : List (ℕ × ℕ)} (o : ℕ) (row : ℕ → ℕ × ℕ → 𝕋)
    (b : ℕ → 𝕋) (relu : Bool) (i : Fin T.length) (j : Fin S.length) : -- --- CONCL ---
    (ReluGraph.step_layer S T o row b relu).W i j =
      if T[i].1 = o then row T[i].2 S[j] else
        if S[j] = T[i] then one else zero := by -- --- PROOF ---
  exact (congrArg (fun r : Vector 𝕋 S.length => r.get j) (ReluGraph.aux_get_ofFn _ i)).trans
    (ReluGraph.aux_get_ofFn _ j)

/-- The value of entry `i` before the ReLU: its row's, or, where it is carried on, its own. -/
private theorem ReluGraph.aux_before {S T : List (ℕ × ℕ)} (o : ℕ) (row : ℕ → ℕ × ℕ → 𝕋)
    (b : ℕ → 𝕋) (relu : Bool) (v : ℕ × ℕ → ℝ) (hS : S.Nodup) (hT : ∀ e ∈ T, e.1 ≠ o → e ∈ S)
    (i : Fin T.length) : -- --- CONCL ---
    ∑ j : Fin S.length, toReal ((ReluGraph.step_layer S T o row b relu).W i j) * v S[j] +
        toReal ((ReluGraph.step_layer S T o row b relu).b i) =
      if T[i].1 = o then ReluGraph.aux_value S (row T[i].2) (b T[i].2) v
        else v T[i] := by -- --- PROOF ---
  have hb : (ReluGraph.step_layer S T o row b relu).b i =
      if T[i].1 = o then b T[i].2 else zero := ReluGraph.aux_get_ofFn _ i
  simp only [ReluGraph.aux_weights, hb]
  split_ifs with ho
  · rw [ReluGraph.aux_value, ← ReluGraph.aux_sum S fun e => toReal (row T[i].2 e) * v e]
  · rw [ReluGraph.aux_sum S fun e => toReal (if e = T[i] then (one : 𝕋) else zero) * v e,
      ← List.sum_toFinset _ hS, Finset.sum_eq_single_of_mem _
        (List.mem_toFinset.mpr (hT _ (List.getElem_mem _) ho)), toReal_zero, add_zero]
    · simp [toReal_one]
    · intro e _ he
      simp [he, toReal_zero]

/-- A layer from the entries `S` to `T`, and then the layers `L`: the entries carried on keep their
values, the others have their rows' after the ReLU. -/
private theorem ReluGraph.aux_layer {k : ℕ} {S T : List (ℕ × ℕ)} (o : ℕ)
    (row : ℕ → ℕ × ℕ → 𝕋) (b : ℕ → 𝕋) (relu : Bool) {L : List (ReluLayer 𝕋)} {y : Vec ℝ k}
    (v : ℕ × ℕ → ℝ) (hS : S.Nodup) (hT : ∀ e ∈ T, e.1 ≠ o → e ∈ S)
    (hv : ∀ i, (o, i) ∈ T → v (o, i) = if relu then
      Real.relu (ReluGraph.aux_value S (row i) (b i) v) else ReluGraph.aux_value S (row i) (b i) v)
    (h : ReluGraph.aux_Gives L (fun i : Fin T.length => v T[i]) y) : -- --- CONCL ---
    ReluGraph.aux_Gives (ReluGraph.step_layer S T o row b relu :: L)
      (fun i : Fin S.length => v S[i]) y := by -- --- PROOF ---
  let N := ReluGraph.step_layer S T o row b relu
  let z : Fin T.length → ℝ := fun i =>
    ∑ j : Fin S.length, toReal (N.W i j) * v S[j] + toReal (N.b i)
  have hz : ∀ i, z i = _ := ReluGraph.aux_before o row b relu v hS hT
  have hp : ∀ i : Fin T.length, N.pass i = (T[i].1 != o) := fun i => ReluGraph.aux_get_ofFn _ i
  -- the entries after the layer
  have key : ∀ i : Fin T.length,
      (if relu then Real.reluUnless (N.pass i) (z i) else z i) = v T[i] := by
    intro i
    have hi : T[i] ∈ T := List.getElem_mem _
    by_cases ho : T[i].1 = o
    · -- an entry of the layer
      have he : T[i] = (o, T[i].2) := Prod.ext ho rfl
      have h1 := hv T[i].2 (he ▸ hi)
      rw [← he] at h1
      cases relu
      · simp only [Bool.false_eq_true, if_false] at h1 ⊢
        rw [hz, if_pos ho, h1]
      · simp only [if_true] at h1 ⊢
        rw [hz, hp, if_pos ho, h1, bne_eq_false_iff_eq.mpr ho]
        rfl
    · -- an entry carried on
      cases relu
      · simp only [Bool.false_eq_true, if_false]
        rw [hz, if_neg ho]
      · simp only [if_true]
        rw [hz, hp, if_neg ho, bne_iff_ne.mpr ho]
        rfl
  obtain ⟨hk, h⟩ := h
  have hd : ReluLayer.outDim S.length (N :: L) = ReluLayer.outDim T.length L := by
    rw [ReluLayer.outDim]
    exact if_pos rfl
  refine ⟨hd.trans hk, fun i => ?_⟩
  have hf : (fun i : Fin T.length => v T[i]) =
      if relu then fun i => Real.reluUnless (N.pass i) (z i) else z := by
    funext i
    rw [← key i]
    cases relu <;> rfl
  rw [← h i, hf]
  -- the cast along the output's dimension
  have hc : ∀ {d d' : ℕ} (e : d = d') (h₂ : Vec ℝ d = Vec ℝ d') (z : Vec ℝ d) (i : Fin d'),
      cast h₂ z i = z (Fin.cast e.symm i) := by
    intro d d' e h₂ z i
    subst e
    rfl
  rw [ReluLayer.chainReal]
  exact (congrFun (dif_pos rfl) _).trans (hc hd.symm _ _ _)

/-- The entries of an output. -/
private theorem ReluGraph.aux_block {o m : ℕ} {e : ℕ × ℕ} :
    e ∈ ReluGraph.step_block o m ↔ e.1 = o ∧ e.2 < m := by
  simp only [ReluGraph.step_block, List.mem_map, List.mem_range]
  exact ⟨fun ⟨_, hi, h⟩ => h ▸ ⟨rfl, hi⟩, fun ⟨h, hi⟩ => ⟨e.2, hi, h ▸ rfl⟩⟩

/-- Entry `i` of an output's entries. -/
private theorem ReluGraph.aux_blockGet (o m i : ℕ) (h : i < (ReluGraph.step_block o m).length) :
    (ReluGraph.step_block o m)[i] = (o, i) := by
  simp [ReluGraph.step_block]

/-- An output's entries are different. -/
private theorem ReluGraph.aux_blockNodup (o m : ℕ) : (ReluGraph.step_block o m).Nodup :=
  List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2

/-- A map's rows over entries that hold its source's are the map at that output. -/
private theorem ReluGraph.aux_map {m n o : ℕ} (W : Mat 𝕋 m n) {S : List (ℕ × ℕ)} (hS : S.Nodup)
    (ho : ∀ j < n, (o, j) ∈ S) {v : ℕ × ℕ → ℝ} {x : Vec ℝ n} (hx : ∀ j : Fin n, v (o, j) = x j)
    (i : Fin m) : -- --- CONCL ---
    (S.map fun e => toReal (ReluGraph.step_map o W i e) * v e).sum =
      ∑ j, toReal (W i j) * x j := by -- --- PROOF ---
  rw [← List.sum_toFinset _ hS]
  let f : Fin n ↪ ℕ × ℕ := ⟨fun j => (o, j.val), fun _ _ h => Fin.ext (Prod.mk.inj h).2⟩
  have : ∑ j, toReal (W i j) * x j =
      ∑ e ∈ Finset.univ.map f, toReal (ReluGraph.step_map o W i e) * v e := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, ReluGraph.step_map, hx]
  rw [this]
  symm
  refine Finset.sum_subset (fun e he => ?_) fun e _ he => ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp he
    exact List.mem_toFinset.mpr (ho j j.2)
  · have : ¬(e.1 = o ∧ i.val < m ∧ e.2 < n) := fun h => he
      (Finset.mem_map.mpr ⟨⟨e.2, h.2.2⟩, Finset.mem_univ _, Prod.ext h.1.symm rfl⟩)
    rw [ReluGraph.step_map, dif_neg this, toReal_zero, zero_mul]

/-- Entry `i` of an output, summed over the output's entries. -/
private theorem ReluGraph.aux_pick {o m : ℕ} (v : ℕ × ℕ → ℝ) {i : ℕ}
    (hi : i < m) : -- --- CONCL ---
    ((ReluGraph.step_block o m).map fun e => if e.2 = i then v e else 0).sum =
      v (o, i) := by -- --- PROOF ---
  rw [← List.sum_toFinset _ (ReluGraph.aux_blockNodup o m),
    Finset.sum_eq_single_of_mem (o, i) (List.mem_toFinset.mpr (ReluGraph.aux_block.mpr ⟨rfl, hi⟩))]
  · simp
  · exact fun e he hne => if_neg fun h =>
      hne (Prod.ext (ReluGraph.aux_block.mp (List.mem_toFinset.mp he)).1 h)

/-- The values of the entries are those of the outputs. -/
private def ReluGraph.aux_Agrees {Γ : List ℕ} (e : GraphEnv (Vec ℝ) Γ) (v : ℕ × ℕ → ℝ) : Prop :=
  ∀ (p : Fin Γ.length) (a : Fin (Γ.get p)), v (ReluGraph.step_number Γ p, a) = e p a

/-- The residuals' images, one after the other, and then `next`, which reads the entries `R` they
leave: numbers from `o` on, whose entries `i` sum to the residuals' share of entry `i`. -/
private theorem ReluGraph.aux_residuals {Γ : List ℕ} {m k : ℕ} {S T : List (ℕ × ℕ)}
    {e : GraphEnv (Vec ℝ) Γ} {v : ℕ × ℕ → ℝ} (hv : ReluGraph.aux_Agrees e v)
    {y : Vec ℝ k} (rs : List (GraphResidual 𝕋 Γ m)) (o : ℕ)
    (next : List (ℕ × ℕ) → List (ReluLayer 𝕋)) (hS : (S ++ T).Nodup)
    (hlt : ∀ e ∈ S ++ T, e.1 < o)
    (hr : ∀ r ∈ rs, ∀ a < Γ.get r.src, (ReluGraph.step_number Γ r.src, a) ∈ S)
    (hq : ∀ q r, rs[q]? = some r → ∀ i : Fin m,
      v (o + q, i) = ∑ j, toReal (r.R i j) * e r.src j)
    (hnext : ∀ R : List (ℕ × ℕ), (S ++ R ++ T).Nodup → (∀ e ∈ R, o ≤ e.1) →
      (∀ i : Fin m, (R.map fun e => if e.2 = i.val then v e else 0).sum =
        (rs.map fun r => ∑ j, toReal (r.R i j) * e r.src j).sum) →
      ReluGraph.aux_Gives (next R) (fun i : Fin (S ++ R ++ T).length => v (S ++ R ++ T)[i])
        y) : -- --- CONCL ---
    ReluGraph.aux_Gives (ReluGraph.step_residuals S T o rs next)
      (fun i : Fin (S ++ T).length => v (S ++ T)[i]) y := by -- --- PROOF ---
  induction rs generalizing o next with
  | nil =>
    rw [ReluGraph.step_residuals]
    exact ReluGraph.aux_congr (by simp) (hnext [] (by simpa using hS) (by simp) (by simp))
  | cons r rs ih =>
    rw [ReluGraph.step_residuals]
    refine ih (o + 1) _ (fun e he => (hlt e he).trans (Nat.lt_succ_self o))
      (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))
      (fun q r' h' i => by rw [Nat.add_right_comm]; exact hq (q + 1) r' (by simpa using h') i) ?_
    intro R hR hge hsum
    -- the image of `r`, output number `o`, behind `R`
    have hnd : (S ++ (R ++ ReluGraph.step_block o m) ++ T).Nodup := by
      have hp : (S ++ (R ++ ReluGraph.step_block o m) ++ T).Perm
          (ReluGraph.step_block o m ++ (S ++ R ++ T)) := by
        rw [← List.append_assoc S, List.append_assoc (S ++ R)]
        exact (List.perm_append_comm_assoc _ _ _)
      rw [hp.nodup_iff, List.nodup_append]
      refine ⟨ReluGraph.aux_blockNodup o m, hR, fun a ha b hb hab => ?_⟩
      -- its number is new
      have h1 := (ReluGraph.aux_block.mp ha).1
      subst hab
      simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · exact absurd h1 (hlt a (List.mem_append_left _ hb)).ne
      · have := hge a hb
        omega
      · exact absurd h1 (hlt a (List.mem_append_right _ hb)).ne
    -- the layer that adds it, and then `next`
    refine ReluGraph.aux_layer o _ _ false v hR (fun e he hne => ?_) (fun i hi => ?_)
      (hnext _ hnd (fun e he => ?_) fun i => ?_)
    · simp only [List.mem_append] at he ⊢
      rcases he with (he | he | he) | he
      · exact Or.inl (Or.inl he)
      · exact Or.inl (Or.inr he)
      · exact absurd (ReluGraph.aux_block.mp he).1 hne
      · exact Or.inr he
    · -- the value of its row
      have him : i < m := by
        simp only [List.mem_append] at hi
        rcases hi with (hi | hi | hi) | hi
        · exact absurd (hlt _ (List.mem_append_left _ hi)) (lt_irrefl o)
        · exact absurd (hge _ hi) (Nat.not_succ_le_self o)
        · exact (ReluGraph.aux_block.mp hi).2
        · exact absurd (hlt _ (List.mem_append_right _ hi)) (lt_irrefl o)
      have h0 := hq 0 r rfl ⟨i, him⟩
      rw [if_neg Bool.false_ne_true, ReluGraph.aux_value, toReal_zero, add_zero,
        ReluGraph.aux_map r.R hR (fun j hj => List.mem_append_left _
          (List.mem_append_left _ (hr r List.mem_cons_self j hj))) (hv r.src) ⟨i, him⟩]
      exact h0
    · rcases List.mem_append.mp he with he | he
      · exact (Nat.le_succ o).trans (hge e he)
      · exact (ReluGraph.aux_block.mp he).1.ge
    · rw [List.map_append, List.sum_append, hsum i, ReluGraph.aux_pick v i.2, List.map_cons,
        List.sum_cons, add_comm]
      congr 1
      exact hq 0 r rfl i

/-- The layers from the entries `S` on give the network's output, where `S` holds each output that
is still read, and at the end the last output alone. -/
private theorem ReluGraph.aux_run {Γ : List ℕ} {k : ℕ} (G : ReluGraph 𝕋 Γ k)
    (S : List (ℕ × ℕ)) (e : GraphEnv (Vec ℝ) Γ) (v : ℕ × ℕ → ℝ) (hv : ReluGraph.aux_Agrees e v)
    (hS : S.Nodup) (hlt : ∀ a ∈ S, a.1 < Γ.length)
    (hr : ∀ p : Fin Γ.length, ReluGraph.step_reads G (ReluGraph.step_number Γ p) = true →
      ∀ a < Γ.get p, (ReluGraph.step_number Γ p, a) ∈ S)
    (hd : ∀ (k' : ℕ) (Γ' : List ℕ), Γ = k' :: Γ' → (∀ o, ReluGraph.step_reads G o = false) →
      S = ReluGraph.step_block Γ'.length k') : -- --- CONCL ---
    ReluGraph.aux_Gives (G.step_run S) (fun i : Fin S.length => v S[i])
      (G.network.eval e) := by -- --- PROOF ---
  induction G generalizing S v with
  | @done k Γ =>
    obtain rfl := hd k Γ rfl fun _ => rfl
    have hlen : (ReluGraph.step_block Γ.length k).length = k := by simp [ReluGraph.step_block]
    refine ⟨hlen, fun i => ?_⟩
    have := hv ⟨0, Nat.succ_pos _⟩ i
    rw [ReluGraph.network, Real.GraphNet.eval, ← this]
    simp only [ReluGraph.step_run, ReluLayer.chainReal]
    exact congrArg v ((ReluGraph.aux_blockGet _ _ _ (Fin.cast hlen.symm i).2).trans
      (by simp [ReluGraph.step_number]))
  | @layer Γ m k L rest ih =>
    -- the layer's output, and the values with it and the images before it
    rw [ReluGraph.network, Real.GraphNet.eval]
    set y := (_ : Real.GraphAct m).apply (Real.GraphLayer.preact _ e) with hy
    set z : ℕ → ℝ := fun i => if h : i < m then
      ∑ j, toReal (L.W ⟨i, h⟩ j) * e L.src j + toReal (L.b ⟨i, h⟩) else 0 with hz
    let v' : ℕ × ℕ → ℝ := fun a => if a.1 < Γ.length then v a else
      if a.1 = Γ.length then (if h : a.2 < m then y ⟨a.2, h⟩ else 0) else
      if a.1 = Γ.length + 1 then z a.2 else
        match L.residuals[a.1 - (Γ.length + 2)]? with
        | some r => if h : a.2 < m then ∑ j, toReal (r.R ⟨a.2, h⟩ j) * e r.src j else 0
        | none => 0
    -- the outputs before have lower numbers
    have hnum : ∀ p : Fin Γ.length, ReluGraph.step_number Γ p < Γ.length := fun p => by
      have := p.2
      unfold ReluGraph.step_number
      omega
    have hv' : ReluGraph.aux_Agrees e v' := fun p a => by
      rw [← hv p a]
      exact if_pos (hnum p)
    have hSv : (fun i : Fin S.length => v S[i]) = fun i : Fin S.length => v' S[i] := by
      funext i
      exact (if_pos (hlt _ (List.getElem_mem _))).symm
    have hyv : ∀ i : Fin m, v' (Γ.length, i) = y i := fun i => by simp [v']
    -- the entries after the layer
    set T := S.filter (fun a => ReluGraph.step_reads rest a.1) ++
      ReluGraph.step_block Γ.length m with hT
    have hTnd : T.Nodup := List.nodup_append.mpr ⟨hS.filter _, ReluGraph.aux_blockNodup _ _,
      fun a ha b hb hab => (hlt a (List.mem_filter.mp ha).1).ne
        (hab ▸ (ReluGraph.aux_block.mp hb).1)⟩
    -- the layers after it
    have hrest : ReluGraph.aux_Gives (rest.step_run T) (fun i : Fin T.length => v' T[i])
        (rest.network.eval (GraphEnv.cons y e)) := by
      refine ih T (GraphEnv.cons y e) v' (fun p => ?_) hTnd (fun a ha => ?_) (fun p => ?_) ?_
      · refine Fin.cases (fun a => ?_) (fun p a => ?_) p
        · exact hyv a
        · have : ReluGraph.step_number (m :: Γ) p.succ = ReluGraph.step_number Γ p := by
            simp [ReluGraph.step_number, Nat.sub_sub, Nat.add_comm]
          rw [this]
          exact hv' p a
      · rcases List.mem_append.mp ha with ha | ha
        · exact (hlt a (List.mem_filter.mp ha).1).trans (Nat.lt_succ_self _)
        · rw [(ReluGraph.aux_block.mp ha).1]
          exact Nat.lt_succ_self _
      · -- the outputs still read are entries
        refine Fin.cases (fun _ a ha => ?_) (fun p hp a ha => ?_) p
        · exact List.mem_append_right _ (ReluGraph.aux_block.mpr ⟨rfl, ha⟩)
        · have hn : ReluGraph.step_number (m :: Γ) p.succ = ReluGraph.step_number Γ p := by
            simp [ReluGraph.step_number, Nat.sub_sub, Nat.add_comm]
          rw [hn] at hp ⊢
          refine List.mem_append_left _ (List.mem_filter.mpr ⟨hr p ?_ a ha, hp⟩)
          simp [ReluGraph.step_reads, hp]
      · intro k' Γ' h hn
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        rw [hT, List.filter_eq_nil_iff.mpr fun a _ => by simp [hn a.1], List.nil_append]
    -- the source and the residuals are among the entries
    have hsrc : ∀ a < Γ.get L.src, (ReluGraph.step_number Γ L.src, a) ∈ S :=
      hr L.src (by simp [ReluGraph.step_reads])
    have hres : ∀ r ∈ L.residuals, ∀ a < Γ.get r.src, (ReluGraph.step_number Γ r.src, a) ∈ S :=
      fun r h => hr r.src (by
        simp only [ReluGraph.step_reads, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl (Or.inr ⟨r, h, by simp⟩))
    have hmem : ∀ {S' : List (ℕ × ℕ)}, (∀ a ∈ S, a ∈ S') →
        ∀ a ∈ T, a.1 ≠ Γ.length → a ∈ S' := fun h a ha hne => by
      rcases List.mem_append.mp ha with ha | ha
      · exact h a (List.mem_filter.mp ha).1
      · exact absurd (ReluGraph.aux_block.mp ha).1 hne
    have hTm : ∀ i, (Γ.length, i) ∈ T → i < m := fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · exact absurd (hlt _ (List.mem_filter.mp hi).1) (lt_irrefl _)
      · exact (ReluGraph.aux_block.mp hi).2
    -- the layer's output from its input `z + Σ R x`
    have hact : ∀ i (h : i < m) (t : ℝ), t = z i + (L.residuals.map fun r =>
        ∑ j, toReal (r.R ⟨i, h⟩ j) * e r.src j).sum →
        v' (Γ.length, i) = if L.relu then Real.relu t else t := by
      intro i h t ht
      rw [hyv ⟨i, h⟩, hy, ht]
      cases L.relu <;>
        simp [Real.GraphAct.apply, Real.GraphLayer.preact, hz, h, List.map_map, Function.comp_def,
          toRealMat, toRealVec]
    -- the source's image with the bias
    have hmap : ∀ i, i < m → ReluGraph.aux_value S
        (ReluGraph.step_map (ReluGraph.step_number Γ L.src) L.W i)
        (if h : i < m then L.b ⟨i, h⟩ else zero) v' = z i := by
      intro i h
      rw [ReluGraph.aux_value, ReluGraph.aux_map L.W hS hsrc (hv' L.src) ⟨i, h⟩]
      simp [hz, h]
    rw [hSv, ReluGraph.step_run]
    dsimp only
    split_ifs with hemp
    · -- no residual
      refine ReluGraph.aux_layer _ _ _ _ v' hS (hmem fun _ h => h) (fun i hi => ?_) hrest
      refine hact i (hTm i hi) _ ?_
      rw [hmap i (hTm i hi), List.isEmpty_iff.mp hemp]
      simp
    · -- the source's image, the residuals', and their sum
      set B := ReluGraph.step_block (Γ.length + 1) m with hB
      have hBnd : (S ++ B).Nodup := List.nodup_append.mpr ⟨hS, ReluGraph.aux_blockNodup _ _,
        fun a ha b hb hab => by
          have h1 := hlt a ha
          have h2 := (ReluGraph.aux_block.mp hb).1
          subst hab
          omega⟩
      refine ReluGraph.aux_layer _ _ _ _ v' hS (fun a ha hne => ?_) (fun i hi => ?_) ?_
      · rcases List.mem_append.mp ha with ha | ha
        · exact ha
        · exact absurd (ReluGraph.aux_block.mp ha).1 hne
      · have him : i < m := by
          rcases List.mem_append.mp hi with hi | hi
          · exact absurd (hlt _ hi) (by simp)
          · exact (ReluGraph.aux_block.mp hi).2
        rw [if_neg Bool.false_ne_true, hmap i him]
        simp [v']
      · -- the residuals' images
        refine ReluGraph.aux_residuals hv' L.residuals _ _ hBnd (fun a ha => ?_) hres
          (fun q r hq i => ?_) fun R hR hge hsum => ?_
        · rcases List.mem_append.mp ha with ha | ha
          · exact (hlt a ha).trans (by omega)
          · rw [(ReluGraph.aux_block.mp ha).1]
            omega
        · have h1 : ¬Γ.length + 2 + q < Γ.length := by omega
          have h2 : Γ.length + 2 + q ≠ Γ.length := by omega
          have h3 : Γ.length + 2 + q ≠ Γ.length + 1 := by omega
          simp only [v', if_neg h1, if_neg h2, if_neg h3, Nat.add_sub_cancel_left, hq, i.2,
            dif_pos, Fin.eta]
        · -- the sum of all, and the ReLU
          refine ReluGraph.aux_layer _ _ _ _ v' hR (hmem fun a ha =>
            List.mem_append_left _ (List.mem_append_left _ ha)) (fun i hi => ?_) hrest
          have him := hTm i hi
          refine hact i him _ ?_
          -- the sum over the images' entries `i`
          have hrow : ∀ l : List (ℕ × ℕ), (∀ a ∈ l, Γ.length < a.1) →
              (l.map fun a => toReal (if Γ.length < a.1 ∧ a.2 = i then (one : 𝕋) else zero) *
                v' a) =
                l.map fun a => if a.2 = i then v' a else 0 := fun l hl => by
            refine List.map_congr_left fun a ha => ?_
            by_cases h : a.2 = i <;> simp [hl a ha, h, toReal_one, toReal_zero]
          -- none among the outputs before
          have hzero : (S.map fun a => toReal (if Γ.length < a.1 ∧ a.2 = i then (one : 𝕋) else
              zero) * v' a).sum = 0 := by
            refine List.sum_eq_zero fun t ht => ?_
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
            have := hlt a ha
            simp [Nat.not_lt.mpr this.le, toReal_zero]
          rw [ReluGraph.aux_value, List.map_append, List.map_append, List.sum_append,
            List.sum_append, hzero, hrow R fun a ha => by have := hge a ha; omega,
            hrow B fun a ha => by rw [(ReluGraph.aux_block.mp ha).1]; omega,
            hsum ⟨i, him⟩, ReluGraph.aux_pick v' him, toReal_zero]
          simp only [v', Nat.not_succ_lt_self, if_false, Nat.succ_ne_self, if_true]
          ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluGraph.layers_chainReal {n k : ℕ} (G : ReluGraph 𝕋 [n] k)
    (x : Vec ℝ n) : -- --- CONCL ---
    ∃ h : ReluLayer.outDim n G.layers = k, ∀ i : Fin k,
      ReluLayer.chainReal n G.layers x (Fin.cast h.symm i) =
        G.network.eval (GraphEnv.cons x fun p => p.elim0) i := by -- --- PROOF ---
  have hlen : (ReluGraph.step_block 0 n).length = n := by simp [ReluGraph.step_block]
  -- the input's entries
  have key := G.aux_run (ReluGraph.step_block 0 n) (GraphEnv.cons x fun p => p.elim0)
    (fun a => if h : a.2 < n then x ⟨a.2, h⟩ else 0) (fun p a => ?_)
    (ReluGraph.aux_blockNodup 0 n) (fun a ha => by simp [(ReluGraph.aux_block.mp ha).1])
    (fun p _ a ha => ?_) fun k' Γ' h _ => ?_
  · -- the entries' list has the length of the input
    have hx : ∀ {n' : ℕ} (hn : n' = n) (x' : Vec ℝ n'), (∀ i, x' i = x (Fin.cast hn i)) →
        ReluGraph.aux_Gives G.layers x' (G.network.eval (GraphEnv.cons x fun p => p.elim0)) →
        ReluGraph.aux_Gives G.layers x (G.network.eval (GraphEnv.cons x fun p => p.elim0)) := by
      intro n' hn x' hx' h
      subst hn
      rwa [show x' = x from funext hx'] at h
    refine hx hlen _ (fun i => ?_) key
    have : (ReluGraph.step_block 0 n)[i] = (0, i.val) := ReluGraph.aux_blockGet _ _ _ i.2
    simp only [this]
    exact dif_pos (i.2.trans_eq hlen)
  · obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact dif_pos a.2
  · obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ReluGraph.aux_block.mpr ⟨rfl, ha⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
