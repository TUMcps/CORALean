module

public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.NN.Operations.ReluLayerEncloseChain
public import CORALean.NN.Operations.ReluChainEnclose
public import CORALean.NN.Operations.ReluChainOfReluLayers
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import Batteries.Data.Vector.Lemmas

@[expose] public section

/-!
# The enclosure of a ReLU chain at exact numbers is `ReluChain.enclose`

`ReluLayer.encloseChain` runs on any scalar. On ℝ, where no operation rounds, with every error a
generator and a slope in `[0, 1]` for every neuron, it computes the center and the generators of
`ReluChain.enclose`: the function whose derivative `ReluChain.slopeGradient` is.

## Inputs
* `n` – the inputs
* `L` – the layers
* `K` – the number of slope arrays
* `N` – their length
* `α` – the slopes, of the ReLU layer `k` and its neuron `i`
* `Z` – the input set

## Hypotheses
* `hK` – there is an array for every layer
* `hN` – and in it an entry for every neuron
* `hα` – the slopes lie in `[0, 1]`
* `hinf` – the input set has no error box, its lower end is zero
* `hsup` – and its upper end

## Conclusion
* the output's center and generators are those of `ReluChain.enclose`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix
open FloatOps (addUp addDown mulUp mulDown maximum minimum half le)


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `Z` has the center `c`, the generators `G` and no error, up to the names of its sizes. -/
private def ReluLayer.aux_Is {d : ℕ} (Z : Zonotope (Vec ℝ d)) {k q : ℕ} (c : Vec ℝ k)
    (G : Fin q → Vec ℝ k) : Prop :=
  ∃ (hk : k = d) (hh : Z.h = q), (∀ i, Z.c (Fin.cast hk i) = c i) ∧
    (∀ j i, Z.G j (Fin.cast hk i) = G (Fin.cast hh j) i) ∧ Z.I_error.inf = 0 ∧ Z.I_error.sup = 0

/-- A cast of the dimension changes nothing. -/
private theorem ReluLayer.aux_cast {d d' : ℕ} (e : d = d')
    (h : Zonotope (Vec ℝ d) = Zonotope (Vec ℝ d')) {Z : Zonotope (Vec ℝ d)} {k q : ℕ}
    {c : Vec ℝ k} {G : Fin q → Vec ℝ k} (hZ : ReluLayer.aux_Is Z c G) :
    ReluLayer.aux_Is (cast h Z) c G := by
  subst e
  exact hZ

/-- On ℝ the rounded sums are the sum. -/
private theorem ReluLayer.aux_sumUp {n : ℕ} (f : Fin n → ℝ) : -- --- CONCL ---
    sumUp f = ∑ i, f i := by -- --- PROOF ---
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumUp, ih, Fin.sum_univ_succ]
    rfl

private theorem ReluLayer.aux_sumDown {n : ℕ} (f : Fin n → ℝ) : -- --- CONCL ---
    sumDown f = ∑ i, f i := by -- --- PROOF ---
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumDown, ih, Fin.sum_univ_succ]
    rfl

/-- The operations of ℝ, by their usual names. -/
private theorem ReluLayer.aux_ops (a b : ℝ) :
    addUp a b = a + b ∧ addDown a b = a + b ∧ mulUp a b = a * b ∧ mulDown a b = a * b ∧
      maximum a b = max a b ∧ minimum a b = min a b ∧
      subUp a b = a - b ∧ subDown a b = a - b ∧ half a = a / 2 ∧
      le a b = decide (a ≤ b) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, (sub_eq_add_neg a b).symm, (sub_eq_add_neg a b).symm, rfl,
    rfl⟩

private theorem ReluLayer.aux_neg (a : ℝ) : FloatOps.neg a = -a := rfl

/-- The linear part of a layer, the zero generators of its padding included. -/
private noncomputable def ReluLayer.aux_linear {n m : ℕ} (W : Mat ℝ m n) (b : Vec ℝ m)
    (Z : Zonotope (Vec ℝ n)) : Zonotope (Vec ℝ m) :=
  let P := ((Zonotope.mtimes W Z).plus (Zonotope.point b)).materialise
  { h := P.h + (Z.h - P.h), c := P.c
    G := fun j i => if hj : j.1 < P.h then P.G ⟨j.1, hj⟩ i else FloatOps.zero
    I_error := P.I_error }

/-- A map without rounding keeps the exact form. -/
private theorem ReluLayer.aux_mtimes {n m q : ℕ} (W : Mat ℝ m n) {Z : Zonotope (Vec ℝ n)}
    {c : Vec ℝ n} {G : Fin q → Vec ℝ n} (h : ReluLayer.aux_Is Z c G) : -- --- CONCL ---
    ReluLayer.aux_Is (Zonotope.mtimes W Z) (W *ᵥ c) fun j => W *ᵥ G j := by -- --- PROOF ---
  obtain ⟨_, rfl, hc, hG, h₁, h₂⟩ := h
  obtain rfl : Z.c = c := funext hc
  obtain rfl : Z.G = G := funext fun j => funext (hG j)
  have e : ∀ v : Vec ℝ n, mulVecUp W v = W *ᵥ v ∧ mulVecDown W v = W *ᵥ v := fun v =>
    ⟨funext fun i => ReluLayer.aux_sumUp _, funext fun i => ReluLayer.aux_sumDown _⟩
  refine ⟨rfl, rfl, fun i => congrFun (e _).2 i, fun j i => congrFun (e _).2 i, ?_, ?_⟩
  all_goals
    funext i
    simp only [Zonotope.mtimes, Interval.plus, Interval.mtimes, Zonotope.mtimesResidual,
      Interval.residual, Zonotope.generatorError, Interval.symmetric, Vector.get_ofFn, radius,
      matMulDiff, matMulUp, matMulDown, dotUp, dotDown, absolute, h₁, h₂, ReluLayer.aux_ops,
      ReluLayer.aux_neg, ReluLayer.aux_sumUp, ReluLayer.aux_sumDown, e, Pi.neg_apply]
    simp

/-- The bias and the padding change nothing but the center. -/
private theorem ReluLayer.aux_linear_is {n m q : ℕ} (W : Mat ℝ m n) (b : Vec ℝ m)
    {Z : Zonotope (Vec ℝ n)} {c : Vec ℝ n} {G : Fin q → Vec ℝ n}
    (h : ReluLayer.aux_Is Z c G) : -- --- CONCL ---
    ReluLayer.aux_Is (ReluLayer.aux_linear W b Z) (W *ᵥ c + b)
      fun j => W *ᵥ G j := by -- --- PROOF ---
  rw [ReluLayer.aux_linear, Zonotope.materialise_eq]
  obtain ⟨_, hh, hc, hG, h₁, h₂⟩ := ReluLayer.aux_mtimes W h
  have hq : Z.h = q := hh
  -- the count, the center, the generators and the error
  refine ⟨rfl, ?_, fun i => congrArg (· + b i) (hc i), fun j i => ?_, ?_, ?_⟩
  · show Z.h + 0 + (Z.h - (Z.h + 0)) = q
    omega
  · have hj : j.1 < Z.h := by
      have : j.1 < Z.h + 0 + (Z.h - (Z.h + 0)) := j.isLt
      omega
    refine Eq.trans ?_ (hG ⟨j.1, hj⟩ i)
    show (if hj : j.1 < Z.h + 0 then Fin.append (Zonotope.mtimes W Z).G _ ⟨j.1, hj⟩ i else _) = _
    rw [dif_pos (by omega)]
    exact congrFun (Fin.append_left (Zonotope.mtimes W Z).G _ ⟨j.1, hj⟩) i
  all_goals
    funext i
    simp only [Zonotope.plus, Interval.plus, Zonotope.centerResidual,
      Interval.residual, Zonotope.point, Interval.origin, h₁, h₂, ReluLayer.aux_ops, Pi.zero_apply]
    exact (by simp : (0 : ℝ) + 0 + (((Zonotope.mtimes W Z).c i + b i) -
      ((Zonotope.mtimes W Z).c i + b i)) = 0)

/-- The relaxation of a neuron at its bounds is its line, but for the slope of a neuron that is
zero. -/
private theorem ReluLayer.aux_line (p : Bool) {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (c : ℝ) {q : ℕ}
    (g : Fin q → ℝ) : -- --- CONCL ---
    let l := c - ∑ j, |g j|
    let u := c + ∑ j, |g j|
    let R := reluRelaxationUnless p fun l u : ℝ =>
      if le u FloatOps.zero then FloatOps.zero else if le FloatOps.zero l then FloatOps.one else a
    let L := ReluLine.atSlope p a c g
    R.slope l u * c = L.slope * c ∧ (∀ j, R.slope l u * g j = L.slope * g j) ∧
      R.offset l u = L.gap / 2 ∧ R.error l u = L.gap / 2 := by -- --- PROOF ---
  intro l u R L
  have hρ : 0 ≤ ∑ j, |g j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hz : (FloatOps.zero : ℝ) = 0 := rfl
  have ho : (FloatOps.one : ℝ) = 1 := rfl
  have hhalf : ∀ x : ℝ, half x = x / 2 := fun _ => rfl
  have hgap : ∀ s : ℝ, reluGapUp s l u = max (u - s * u) (-(s * l)) := fun s => by
    simp only [reluGapUp, ReluLayer.aux_ops, ReluLayer.aux_neg]
  -- the clamp leaves a slope in `[0, 1]`
  have hclamp : ∀ x : ℝ, clampUnit x = max 0 (min 1 x) := fun _ => rfl
  have hR : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → max 0 (min 1 s) = s := fun s h h' => by
    rw [min_eq_right h', max_eq_right h]
  cases p with
  | true => simp [R, L, reluRelaxationUnless, ReluLine.atSlope, hz, ho]
  | false =>
    simp only [R, L, reluRelaxationUnless, reluRelaxation, ReluLine.atSlope, hgap, hhalf, hclamp,
      ReluLayer.aux_ops, hz, ho, decide_eq_true_eq, Bool.false_eq_true, if_false, true_and]
    change _ ∧ _ ∧ _ = (if l < 0 ∧ 0 < u then _ else _) / 2 ∧
      _ = (if l < 0 ∧ 0 < u then _ else _) / 2
    change _ = (if l < 0 ∧ 0 < u then _ else if l < 0 then _ else _) * c ∧
      (∀ j, _ = (if l < 0 ∧ 0 < u then _ else if l < 0 then _ else _) * g j) ∧ _
    rcases le_or_gt u 0 with hu | hu
    · rcases lt_or_ge l 0 with hl | hl
      · -- below zero
        simp [hu, hl, hu.not_gt]
      · -- the neuron is zero
        have h0 : ∑ j, |g j| = 0 := by linarith
        have hc : c = 0 := by linarith
        have hg : ∀ j, g j = 0 := fun j => abs_eq_zero.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0 j (Finset.mem_univ j))
        simp [hu, hl.not_gt, hc, hg]
    · rcases lt_or_ge l 0 with hl | hl
      · -- crossing
        simp [hu, hl, hu.not_ge, hl.not_ge, hR a h₀ h₁, max_comm]
        rfl
      · -- above zero
        simp [hu.not_ge, hl, hl.not_gt]

/-- The sum of two sets without an error. -/
private theorem ReluLayer.aux_plus {n q₁ q₂ : ℕ} {Z₁ Z₂ : Zonotope (Vec ℝ n)} {c₁ c₂ : Vec ℝ n}
    {G₁ : Fin q₁ → Vec ℝ n} {G₂ : Fin q₂ → Vec ℝ n} (h₁ : ReluLayer.aux_Is Z₁ c₁ G₁)
    (h₂ : ReluLayer.aux_Is Z₂ c₂ G₂) : -- --- CONCL ---
    ReluLayer.aux_Is (Z₁.plus Z₂) (fun i => c₁ i + c₂ i)
      (Fin.append G₁ G₂) := by -- --- PROOF ---
  obtain ⟨_, rfl, hc₁, hG₁, hl₁, hu₁⟩ := h₁
  obtain ⟨_, rfl, hc₂, hG₂, hl₂, hu₂⟩ := h₂
  obtain rfl : Z₁.c = c₁ := funext hc₁
  obtain rfl : Z₁.G = G₁ := funext fun j => funext (hG₁ j)
  obtain rfl : Z₂.c = c₂ := funext hc₂
  obtain rfl : Z₂.G = G₂ := funext fun j => funext (hG₂ j)
  refine ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  all_goals
    funext i
    simp only [Zonotope.plus, Interval.plus, Zonotope.centerResidual, Interval.residual, hl₁, hl₂,
      hu₁, hu₂, ReluLayer.aux_ops, Pi.zero_apply]
    simp

/-- The errors `[0, γ]` of a ReLU layer's neurons, none where a neuron is carried on. -/
private theorem ReluLayer.aux_errors {n : ℕ} (pass : Fin n → Bool) {γ : Fin n → ℝ}
    (hγ : ∀ i, pass i = true → γ i = 0) {B : Interval (Vec ℝ n)}
    (hl : ∀ i, B.inf i = 0) (hu : ∀ i, B.sup i = γ i) : -- --- CONCL ---
    ReluLayer.aux_Is (GraphSlots.errors ((GraphSlots.all : GraphSlots ℝ).carry pass) B)
      (fun i => γ i / 2)
      fun t i => if (ReluChain.errors pass).get t = i then γ i / 2 else 0 := by -- --- PROOF ---
  -- the middle of the box and its radius
  have hc : ∀ i, B.center i = γ i / 2 := fun i => by
    simp only [Interval.center, halfUp, hl, hu, ReluLayer.aux_ops, zero_add, le_refl, decide_true,
      if_true]
    rfl
  have hr : ∀ i, B.radiusFrom i = γ i / 2 := fun i => by
    simp only [Interval.radiusFrom, hc, hl, hu, ReluLayer.aux_ops]
    rw [sub_zero, sub_half, max_self]
  have hz : (FloatOps.zero : ℝ) = 0 := rfl
  by_cases hp : (List.finRange n).any pass = true
  · -- the generators of the neurons that are not carried on
    have hown : (List.finRange n).filter (fun i => !(Array.ofFn pass).getD i.val false) =
        ReluChain.errors pass := by
      refine List.filter_congr fun i _ => ?_
      simp [Array.getD]
    have e : GraphSlots.errors ((GraphSlots.all : GraphSlots ℝ).carry pass) B =
        Zonotope.ofRadii ((List.finRange n).filter fun i => !(Array.ofFn pass).getD i.val false)
          (Vector.ofFn B.center) (Vector.ofFn B.radiusFrom) := by
      rw [GraphSlots.carry, if_pos hp]
      rfl
    rw [e, hown]
    have hrest : ∀ i, (if i ∈ ReluChain.errors pass then FloatOps.zero
        else (Vector.ofFn B.radiusFrom).get i) = (0 : ℝ) := fun i => by
      split_ifs with hi
      · rfl
      · rw [Vector.get_ofFn, hr, hγ i (by simpa [ReluChain.errors] using hi), zero_div]
    -- the center, the generators and the rest
    refine ⟨rfl, rfl, fun i => ?_, fun j i => ?_, ?_, ?_⟩
    · simp only [Zonotope.ofRadii, Vector.get_ofFn]
      exact hc i
    · simp only [Zonotope.ofRadii, Vector.get_ofFn, hr]
      rfl
    all_goals
      funext i
      simp only [Zonotope.ofRadii, Vector.get_ofFn, Pi.neg_apply]
      have := hrest i
      simp only [Vector.get_ofFn] at this
      simp [this]
  · -- none is carried on: the generators of the box, in order
    have hall : ReluChain.errors pass = List.finRange n := by
      refine List.filter_eq_self.2 fun i hi => ?_
      simp only [List.any_eq_true, not_exists, not_and] at hp
      simpa using hp i hi
    have e : GraphSlots.errors ((GraphSlots.all : GraphSlots ℝ).carry pass) B = B.zonotope := by
      rw [GraphSlots.carry, if_neg hp]
      rfl
    rw [e]
    have hlen : n = (ReluChain.errors pass).length := by rw [hall, List.length_finRange]
    refine ⟨rfl, hlen, hc, fun (j : Fin n) i => ?_, rfl, rfl⟩
    have hget : (ReluChain.errors pass).get (Fin.cast hlen j) = j := by simp [hall]
    change (if j = i then B.radiusFrom j else FloatOps.zero) =
      if (ReluChain.errors pass).get (Fin.cast hlen j) = i then γ i / 2 else 0
    rw [hget, hr]
    by_cases h : j = i
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h]
      rfl

/-- The relaxations of a ReLU layer on a set without an error. -/
private theorem ReluLayer.aux_relu {n q : ℕ} (pass : Fin n → Bool) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) {T : Zonotope (Vec ℝ n)} {c : Vec ℝ n} {G : Fin q → Vec ℝ n}
    (h : ReluLayer.aux_Is T c G) {R : Fin n → Relaxation ℝ}
    (hR : ∀ i, R i = reluRelaxationUnless (pass i) fun l u =>
      if le u FloatOps.zero then FloatOps.zero else if le FloatOps.zero l then FloatOps.one
        else a i) : -- --- CONCL ---
    let I := T.interval
    ReluLayer.aux_Is ((Zonotope.mtimes (diagonalBlock fun i => (R i).slope (I.inf i) (I.sup i))
        T).plus (GraphSlots.errors ((GraphSlots.all : GraphSlots ℝ).carry pass)
          ⟨fun i => ((R i).box I).inf i, fun i => ((R i).box I).sup i⟩))
      (ReluChain.throughRelu pass a c G).1
      (ReluChain.throughRelu pass a c G).2 := by -- --- PROOF ---
  intro I
  obtain ⟨_, rfl, hc, hG, hl, hu⟩ := id h
  -- the bounds
  have hinf : ∀ i, I.inf i = c i - ∑ j, |G j i| := fun i => by
    simp only [I, Zonotope.interval, hl, radius, absolute, ReluLayer.aux_ops, ReluLayer.aux_neg,
      ReluLayer.aux_sumUp, Pi.zero_apply, add_zero]
    exact congrArg₂ (· - ·) (hc i) (Finset.sum_congr rfl fun j _ =>
      abs_eq_max_neg.symm.trans (congrArg abs (hG j i)))
  have hsup : ∀ i, I.sup i = c i + ∑ j, |G j i| := fun i => by
    simp only [I, Zonotope.interval, hu, radius, absolute, ReluLayer.aux_ops, ReluLayer.aux_neg,
      ReluLayer.aux_sumUp, Pi.zero_apply, add_zero]
    exact congrArg₂ (· + ·) (hc i) (Finset.sum_congr rfl fun j _ =>
      abs_eq_max_neg.symm.trans (congrArg abs (hG j i)))
  set L := fun i => ReluLine.atSlope (pass i) (a i) (c i) fun j => G j i with hL
  have hline := fun i => ReluLayer.aux_line (pass i) (ha i).1 (ha i).2 (c i) fun j => G j i
  simp only [← hR, ← hinf, ← hsup] at hline
  -- the diagonal map
  have hD : ∀ v : Vec ℝ n, (diagonalBlock fun i => (R i).slope (I.inf i) (I.sup i)) *ᵥ v =
      fun i => (R i).slope (I.inf i) (I.sup i) * v i := fun v => by
    have : (diagonalBlock fun i => (R i).slope (I.inf i) (I.sup i)) =
        Matrix.diagonal fun i => (R i).slope (I.inf i) (I.sup i) := by
      ext i j
      rw [Matrix.diagonal_apply]
      rfl
    rw [this]
    funext i
    exact Matrix.mulVec_diagonal _ _ i
  -- the errors, and the sum
  have hE := ReluLayer.aux_errors pass (γ := fun i => (L i).gap)
    (B := ⟨fun i => ((R i).box I).inf i, fun i => ((R i).box I).sup i⟩)
    (fun i hi => by simp [hL, ReluLine.atSlope, hi])
    (fun i => by
      simp only [Relaxation.box, ReluLayer.aux_ops, (hline i).2.2.1, (hline i).2.2.2, sub_self])
    (fun i => by
      simp only [Relaxation.box, ReluLayer.aux_ops, (hline i).2.2.1, (hline i).2.2.2]
      exact add_halves _)
  have hsum := ReluLayer.aux_plus (ReluLayer.aux_mtimes
    (diagonalBlock fun i => (R i).slope (I.inf i) (I.sup i)) h) hE
  simp only [hD, (hline _).1, (hline _).2.1] at hsum
  exact hsum

/-- One layer, with every error a generator. -/
private theorem ReluLayer.aux_layer (L : ReluLayer ℝ) {q N : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hN : L.m ≤ N) {Z : Zonotope (Vec ℝ L.c)} {c : Vec ℝ L.c}
    {G : Fin q → Vec ℝ L.c} (h : ReluLayer.aux_Is Z c G) : -- --- CONCL ---
    let E := L.encloseLayer .all (Array.ofFn fun i : Fin N => a i) Z
    let c' := L.W *ᵥ c + L.b
    let G' := fun j => L.W *ᵥ G j
    (L.relu = false → ReluLayer.aux_Is E c' G') ∧
      (L.relu = true → ReluLayer.aux_Is E (ReluChain.throughRelu L.pass a c' G').1
        (ReluChain.throughRelu L.pass a c' G').2) := by -- --- PROOF ---
  obtain ⟨m, n, W, b, relu, pass⟩ := L
  have hT := ReluLayer.aux_linear_is W b h
  refine ⟨?_, ?_⟩
  · rintro (rfl : relu = false)
    rw [ReluLayer.encloseLayer, Zonotope.materialise_eq]
    exact hT
  · rintro (rfl : relu = true)
    -- the lines at the bounds of the linear part, the slopes from the array
    obtain ⟨R, hR, e⟩ : ∃ R : Fin m → Relaxation ℝ, (∀ i, R i = reluRelaxationUnless (pass i)
          fun l u => if le u FloatOps.zero then FloatOps.zero else if le FloatOps.zero l then
            FloatOps.one else a i) ∧
        ReluLayer.encloseLayer ⟨m, n, W, b, true, pass⟩ .all
            (Array.ofFn fun i : Fin N => a i) Z =
          (let T := ReluLayer.aux_linear W b Z
          let I := T.interval.materialise
          ((Zonotope.mtimes (diagonalBlock fun i => (R i).slope (I.inf i) (I.sup i)) T).plus
            (GraphSlots.errors ((GraphSlots.all : GraphSlots ℝ).carry pass)
              (⟨fun i => ((R i).box I).inf i, fun i => ((R i).box I).sup i⟩ :
                Interval (Vec ℝ m)).materialise)).materialise).materialise := by
      refine ⟨_, fun i => ?_, rfl⟩
      have hi : (Array.ofFn fun i : Fin N => a i)[i.val]? = some (a i) := by
        simp [i.isLt.trans_le hN]
      rw [hi]
      rfl
    rw [e]
    simp only [Zonotope.materialise_eq, Interval.materialise_eq]
    exact ReluLayer.aux_relu pass ha hT hR

/-- The chain, from any exact set on. -/
private theorem ReluLayer.aux_chain (N : ℕ) : -- --- CONCL ---
    ∀ (L : List (ReluLayer ℝ)) (n K : ℕ) (α : ℕ → ℕ → ℝ) {q : ℕ} {Z : Zonotope (Vec ℝ n)}
      {c : Vec ℝ n} {G : Fin q → Vec ℝ n}, L.length ≤ K → (∀ l ∈ L, l.m ≤ N) →
      (∀ k i, 0 ≤ α k i ∧ α k i ≤ 1) → ReluLayer.aux_Is Z c G →
      ReluLayer.aux_Is (ReluLayer.encloseChain n L []
          ((List.range K).map fun k => Array.ofFn fun i : Fin N => α k i) Z)
        ((ReluChain.ofReluLayers n L).2.enclose α c G).1
        ((ReluChain.ofReluLayers n L).2.enclose α c G).2 := by -- --- PROOF ---
  intro L
  induction L with
  | nil => intro n K α q Z c G _ _ _ h; exact h
  | cons L rest ih =>
    intro n K α q Z c G hK hN hα h
    by_cases hn : L.c = n
    · subst hn
      obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at hK; omega⟩
      have hK' : rest.length ≤ K := by simpa using hK
      have hN' : ∀ l ∈ rest, l.m ≤ N := fun l hl => hN l (List.mem_cons_of_mem _ hl)
      have hα' : (List.range (K + 1)).map (fun k => Array.ofFn fun i : Fin N => α k i) =
          (Array.ofFn fun i : Fin N => α 0 i) ::
            (List.range K).map fun k => Array.ofFn fun i : Fin N => α (k + 1) i := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      obtain ⟨h₁, h₂⟩ := ReluLayer.aux_layer L (hα 0) (hN L List.mem_cons_self) h
      rw [ReluLayer.encloseChain, dif_pos rfl, ReluChain.ofReluLayers, dif_pos rfl]
      refine ReluLayer.aux_cast (by rw [ReluLayer.outDim, if_pos rfl]) _ ?_
      cases hr : L.relu
      · -- no ReLU: the slopes stay for the next one
        have := ih L.m (K + 1) α (by omega) hN' hα (h₁ hr)
        rw [hα'] at this ⊢
        simp only [Bool.false_eq_true, if_false, List.tail_nil, List.tail_cons, List.headD_cons,
          List.headD_nil]
        exact this
      · have := ih L.m K (fun k => α (k + 1)) hK' hN' (fun k => hα (k + 1)) (h₂ hr)
        rw [hα']
        simp only [if_true, List.tail_nil, List.tail_cons, List.headD_cons, List.headD_nil]
        exact this
    · -- a layer that does not fit ends both
      rw [ReluLayer.encloseChain, dif_neg hn, ReluChain.ofReluLayers, dif_neg hn]
      exact ReluLayer.aux_cast (by rw [ReluLayer.outDim, if_neg hn]) _ h


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.encloseChain_real (n : ℕ) (L : List (ReluLayer ℝ)) (K N : ℕ) (α : ℕ → ℕ → ℝ)
    (Z : Zonotope (Vec ℝ n)) (hK : L.length ≤ K) (hN : ∀ l ∈ L, l.m ≤ N)
    (hα : ∀ k i, 0 ≤ α k i ∧ α k i ≤ 1) (hinf : Z.I_error.inf = 0)
    (hsup : Z.I_error.sup = 0) : -- --- CONCL ---
    let r := ReluChain.ofReluLayers n L
    let Y := ReluLayer.encloseChain n L []
      ((List.range K).map fun k => Array.ofFn fun i : Fin N => α k i) Z
    ∃ (hk : r.1 = ReluLayer.outDim n L) (hh : Y.h = r.2.gens Z.h),
      (∀ i, Y.c (Fin.cast hk i) = (r.2.enclose α Z.c Z.G).1 i) ∧
      ∀ j i, Y.G j (Fin.cast hk i) =
        (r.2.enclose α Z.c Z.G).2 (Fin.cast hh j) i := by -- --- PROOF ---
  obtain ⟨hk, hh, hc, hG, -⟩ := ReluLayer.aux_chain N L n K α hK hN hα
    (⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, hinf, hsup⟩ : ReluLayer.aux_Is Z Z.c Z.G)
  exact ⟨hk, hh, hc, hG⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
