module

public import CORALean.NN.Operations.ReluChainSlopeGradient
public import CORALean.NN.Operations.ReluChainSlopeGradientFloat
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Theorems.Basic
public import CORALean.NN.Theorems.BracketHoldsSign
public import Batteries.Data.Vector.Lemmas

@[expose] public section

/-!
# The float gradient of the slopes encloses the real one

Every float ReLU chain stands for the real one with its weights (`ReluChain.asReal`). The entry of
the real `ReluChain.slopeGradient` at each neuron of each ReLU layer lies in its bracket, whatever
the slopes, the input set and the derivatives at the output; beyond the arrays both are zero. By
`ReluChain.slopeGradient_hasDerivAt` that real number is the derivative wherever no line has a kink.

## Inputs
* `n` – the inputs
* `m` – the outputs
* `q` – the generators of the input set
* `r` – the network
* `α` – the slopes, one array per ReLU layer
* `c` – the center of the input set
* `G` – its generators
* `gc` – the derivatives in the output's center
* `gG` – the derivatives in its generators
* `k` – a ReLU layer
* `i` – a neuron of it

## Hypotheses
* none

## Conclusion
* the bracket holds the real gradient's entry
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix Float SoundFloatArithmetic
open FloatOps (minimum maximum)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A neuron's bounds, test and line. -/
private theorem ReluChain.aux_line (p : Bool) {A C : Bracket 𝕋} {a c : ℝ} {q : ℕ}
    {G : Fin q → Bracket 𝕋} {g : Fin q → ℝ} (ha : A.Holds a) (hc : C.Holds c)
    (hg : ∀ j, (G j).Holds (g j)) : -- --- CONCL ---
    let L := ReluChain.step_line p A C G
    let L' := ReluLine.atSlope p a c g
    L.l.Holds L'.l ∧ L.u.Holds L'.u ∧ Bracket.Decides L.cross L'.cross ∧
      L.slope.Holds L'.slope ∧ L.gap.Holds L'.gap := by -- --- PROOF ---
  classical
  have hρ := Bracket.holds_sum fun j => (hg j).abs
  have hl := hc.sub hρ
  have hu := hc.add hρ
  -- the tests
  have hbelow : Bracket.Decides
      (if p then some false else Bracket.isNeg (C - Bracket.sum fun j => (G j).abs))
      (p = false ∧ c - ∑ j, |g j| < 0) := by
    cases p
    · simpa using Bracket.Holds.isNeg hl
    · intro v hv
      simp_all
  have hcross := Bracket.Decides.both hbelow (Bracket.Holds.isNeg hu.neg)
  rw [and_assoc, neg_lt_zero] at hcross
  refine ⟨hl, hu, hcross, ?_, ?_⟩
  · exact Bracket.Decides.pick hcross (fun _ => ha) fun _ =>
      Bracket.Decides.pick hbelow (fun _ => Bracket.holds_zero) fun _ => Bracket.holds_one
  · refine Bracket.Decides.pick hcross (fun _ => ?_) fun _ => Bracket.holds_zero
    have h₁ := (ha.mul hl).neg
    have h₂ := hu.sub (ha.mul hu)
    simp only [Bracket.Holds, toReal_maximum]
    exact ⟨max_le_max h₁.1 h₂.1, max_le_max h₁.2 h₂.2⟩

/-- Back through a neuron. -/
private theorem ReluChain.aux_neuron (p : Bool) {A C D₀ R : Bracket 𝕋} {a c d r : ℝ} {q : ℕ}
    {G D : Fin q → Bracket 𝕋} {g d' : Fin q → ℝ} (ha : A.Holds a) (hc : C.Holds c)
    (hg : ∀ j, (G j).Holds (g j)) (hd : D₀.Holds d) (hd' : ∀ j, (D j).Holds (d' j))
    (hr : R.Holds r) : -- --- CONCL ---
    let N := ReluChain.step_neuronFloat (ReluChain.step_line p A C G) A C G D₀ D R
    let N' := ReluLine.backprop p a c g d d' r
    N.1.Holds N'.1 ∧ (∀ j, (N.2.1.get j).Holds (N'.2.1 j)) ∧
      N.2.2.Holds N'.2.2 := by -- --- PROOF ---
  classical
  obtain ⟨hl, hu, hx, hm, -⟩ := ReluChain.aux_line p ha hc hg
  have hleft := Bracket.Holds.isLe (hu.sub (ha.mul hu)) (ha.mul hl).neg
  -- the shares of the bounds
  have hwl := Bracket.Decides.pick (Bracket.Decides.both hx hleft)
    (fun _ => Bracket.Holds.half ha.neg) fun _ => Bracket.holds_zero
  have hwu := Bracket.Decides.pick (Bracket.Decides.both hx hleft.not)
    (fun _ => Bracket.Holds.half (Bracket.holds_one.sub ha)) fun _ => Bracket.holds_zero
  have hgl := (hd.mul hwl).add (hr.mul hwl)
  have hgu := (hd.mul hwu).add (hr.mul hwu)
  refine ⟨?_, fun j => ?_, ?_⟩
  · simpa only [ReluLine.backprop, ReluChain.step_neuronFloat] using ((hd.mul hm).add hgl).add hgu
  · simp only [ReluChain.step_neuronFloat, Vector.get_ofFn]
    simpa only [ReluLine.backprop, ReluChain.step_neuronFloat] using
      (hm.mul (hd' j)).add ((Bracket.Holds.sign (hg j)).mul (hgu.sub hgl))
  · simpa only [ReluLine.backprop, ReluChain.step_neuronFloat] using Bracket.Decides.pick hx
      (fun _ => ((hd.mul hc).add (Bracket.holds_sum fun j => (hd' j).mul (hg j))).add
        (Bracket.Holds.half ((hd.add hr).mul (Bracket.Decides.pick hleft (fun _ => hl.neg)
          fun _ => hu.neg)))) fun _ => Bracket.holds_zero

/-- A matrix on a vector. -/
private theorem ReluChain.aux_map {m n : ℕ} (W : Fin m → Fin n → 𝕋) {X : Vector (Bracket 𝕋) n}
    {x : Vec ℝ n} (hx : ∀ i, (X.get i).Holds (x i)) (i : Fin m) :
    ((ReluChain.step_map W X).get i).Holds (∑ j, toReal (W i j) * x j) := by
  rw [ReluChain.step_map, Vector.get_ofFn]
  exact Bracket.holds_sum fun j => (Bracket.holds_point _).mul (hx j)

/-- The slopes read as reals, zero beyond the arrays. -/
private noncomputable def ReluChain.aux_slopes (α : List (Array 𝕋)) (k i : ℕ) : ℝ :=
  toReal ((α.getD k #[]).getD i FloatOps.zero)

/-- An entry of a vector's array. -/
private theorem ReluChain.aux_getD {β : Type} {n : ℕ} (v : Vector β n) (d : β) {i : ℕ}
    (hi : i < n) : v.toArray.getD i d = v.get ⟨i, hi⟩ := by
  simp [Array.getD, hi, Vector.get]

/-- The whole pass: every derivative in the center, the generators and the slopes. -/
private theorem ReluChain.aux_back : -- --- CONCL ---
    ∀ {n m : ℕ} (r : ReluChain 𝕋 n m) (α : List (Array 𝕋)) {q : ℕ} {C : Vector (Bracket 𝕋) n}
      {c : Vec ℝ n} {G : Vector (Vector (Bracket 𝕋) n) q} {g : Fin q → Vec ℝ n} (gc : Vec 𝕋 m)
      (gG : ℕ → Vec 𝕋 m), (∀ i, (C.get i).Holds (c i)) →
      (∀ j i, ((G.get j).get i).Holds (g j i)) →
      let s := r.step_backFloat α C G gc gG
      let s' := r.asReal.slopeGradient (ReluChain.aux_slopes α) c g (toRealVec gc)
        fun j => toRealVec (gG j)
      (∀ i, (s.1.get i).Holds (s'.1 i)) ∧ (∀ j i, ((s.2.1.get j).get i).Holds (s'.2.1 j i)) ∧
        ∀ k i, ((s.2.2.getD k #[]).getD i (.point FloatOps.zero)).Holds
          (s'.2.2 k i) := by -- --- PROOF ---
  intro n m r
  induction r with
  | nil =>
    intro α q C c G g gc gG _ _
    refine ⟨fun i => ?_, fun j i => ?_, fun k i => ?_⟩
    · simp only [ReluChain.step_backFloat, Vector.get_ofFn]
      exact Bracket.holds_point _
    · simp only [ReluChain.step_backFloat, Vector.get_ofFn]
      exact Bracket.holds_point _
    · simpa [ReluChain.step_backFloat, ReluChain.asReal, ReluChain.slopeGradient] using
        Bracket.holds_zero (𝕋 := 𝕋)
  | linear W b rest ih =>
    intro α q C c G g gc gG hc hg
    -- the set through the layer, then the transpose
    obtain ⟨h₁, h₂, h₃⟩ := ih α (C := Vector.ofFn fun i =>
        (ReluChain.step_map W C).get i + .point (b i)) (c := toRealMat W *ᵥ c + toRealVec b)
      (G := G.map (ReluChain.step_map W)) (g := fun j => toRealMat W *ᵥ g j) gc gG
      (fun i => by
        rw [Vector.get_ofFn]
        exact (ReluChain.aux_map W hc i).add (Bracket.holds_point _))
      (fun j i => by
        rw [Vector.get_map]
        exact ReluChain.aux_map W (hg j) i)
    refine ⟨fun i => ReluChain.aux_map (fun i j => W j i) h₁ i, fun j i => ?_, h₃⟩
    simp only [ReluChain.step_backFloat, Vector.get_map]
    exact ReluChain.aux_map (fun i j => W j i) (h₂ j) i
  | @relu n m pass rest ih =>
    intro α q C c G g gc gG hc hg
    have ha : ∀ i : Fin n, (Bracket.point ((α.headD #[]).getD i.val FloatOps.zero)).Holds
        (ReluChain.aux_slopes α 0 i) := fun i => by
      cases α <;> exact Bracket.holds_point _
    have hα : ReluChain.aux_slopes α.tail = fun k => ReluChain.aux_slopes α (k + 1) := by
      funext k i
      cases α <;> rfl
    -- the lines, and the set after them
    set a : Fin n → Bracket 𝕋 := fun i => .point ((α.headD #[]).getD i.val FloatOps.zero) with hadef
    set L := ReluChain.step_lines pass a C G with hLdef
    have hget : ∀ i, L.get i =
        ReluChain.step_line (pass i) (a i) (C.get i) fun j => (G.get j).get i := fun i => by
      rw [hLdef, ReluChain.step_lines, Vector.get_ofFn]
    have ha : ∀ i, (a i).Holds (ReluChain.aux_slopes α 0 i) := ha
    have hL := fun i => ReluChain.aux_line (pass i) (ha i) (hc i) fun j => hg j i
    simp only [← hget] at hL
    -- a term of the neuron `i`, for the generator that belongs to the neuron `e`
    have hite : ∀ {e i : Fin n} {X : Bracket 𝕋} {x : ℝ}, X.Holds x →
        (if e = i then X else .point FloatOps.zero).Holds (if e = i then x else 0) :=
      fun {e i _ _} h => by
        split_ifs
        · exact h
        · exact Bracket.holds_zero
    obtain ⟨h₁, h₂, h₃⟩ := ih α.tail
      (C := Vector.ofFn fun i => (L.get i).slope * C.get i + Bracket.half (L.get i).gap)
      (G := ReluChain.step_through (Vector.ofFn (ReluChain.errors pass).get) L G)
      (c := (ReluChain.throughRelu pass (ReluChain.aux_slopes α 0) c g).1)
      (g := (ReluChain.throughRelu pass (ReluChain.aux_slopes α 0) c g).2) gc gG
      (fun i => by
        rw [Vector.get_ofFn]
        exact ((hL i).2.2.2.1.mul (hc i)).add (Bracket.Holds.half (hL i).2.2.2.2))
      (fun j i => by
        rw [ReluChain.step_through, Vector.get_ofFn]
        refine Fin.addCases (fun j => ?_) (fun t => ?_) j
        · simp only [ReluChain.throughRelu, Fin.append_left, Vector.get_ofFn]
          exact (hL i).2.2.2.1.mul (hg j i)
        · -- a generator of an error
          simp only [ReluChain.throughRelu, Fin.append_right, Vector.get_ofFn]
          exact hite (Bracket.Holds.half (hL i).2.2.2.2))
    rw [hα] at h₁ h₂ h₃
    -- back through each neuron
    have hN := fun i => ReluChain.aux_neuron (pass i) (ha i) (hc i) (fun j => hg j i) (h₁ i)
      (fun j => h₂ (Fin.castAdd _ j) i) (Bracket.holds_sum fun t =>
        hite (e := (ReluChain.errors pass).get t) (i := i) (h₂ (Fin.natAdd q t) i))
    simp only [← hget] at hN
    refine ⟨fun i => ?_, fun j i => ?_, fun k i => ?_⟩
    · simp only [ReluChain.step_backFloat, Vector.get_map, Vector.get_ofFn]
      exact (hN i).1
    · simp only [ReluChain.step_backFloat, Vector.get_ofFn]
      exact (hN i).2.1 j
    · cases k with
      | succ k => exact h₃ k i
      | zero =>
        simp only [ReluChain.step_backFloat, ReluChain.asReal, ReluChain.slopeGradient,
          List.getD_cons_zero]
        by_cases hi : i < n
        · rw [dif_pos hi, ReluChain.aux_getD _ _ hi]
          simp only [Vector.get_map, Vector.get_ofFn]
          exact (hN ⟨i, hi⟩).2.2
        · rw [dif_neg hi]
          simpa [Array.getD, hi] using Bracket.holds_zero (𝕋 := 𝕋)


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluChain.slopeGradientFloat_outer {n m q : ℕ} (r : ReluChain 𝕋 n m) (α : List (Array 𝕋))
    (c : Vec 𝕋 n) (G : Fin q → Vec 𝕋 n) (gc : Vec 𝕋 m) (gG : ℕ → Vec 𝕋 m)
    (k i : ℕ) : -- --- CONCL ---
    (((r.slopeGradientFloat α c G gc gG).getD k #[]).getD i (.point FloatOps.zero)).Holds
      ((r.asReal.slopeGradient (fun k i => toReal ((α.getD k #[]).getD i FloatOps.zero))
        (toRealVec c) (fun j => toRealVec (G j)) (toRealVec gc)
        fun j => toRealVec (gG j)).2.2 k i) := by -- --- PROOF ---
  refine (ReluChain.aux_back r α gc gG (fun i => ?_) fun j i => ?_).2.2 k i
  · rw [Vector.get_ofFn]
    exact Bracket.holds_point _
  · simp only [Vector.get_ofFn]
    exact Bracket.holds_point _

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
