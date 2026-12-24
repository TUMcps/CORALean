module

public import CORALean.NN.Layers.Operations.PolyErrorFit
public import CORALean.NN.Layers.Definitions.ActivationName
public import CORALean.NN.Layers.Theorems.PolyCellBracketEncloses
public import CORALean.NN.Layers.Theorems.AbsSubShiftConstLe
public import CORALean.NN.Layers.Theorems.SigmoidEnclosureEncloses
public import CORALean.NN.Layers.Theorems.Real.TanhEqSigmoid
public import CORALean.NN.Layers.Theorems.Real.HasDerivAtSigmoid
public import CORALean.NN.Layers.Theorems.Real.SigmoidMono
public import CORALean.NN.Layers.Theorems.Real.SigmoidNeg
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# The recentered fit with its error encloses the activation

`polyErrorFit` for any fit: the bracket over cells, the ReLU's two linear pieces apart, then the
shift with its rounding (`abs_sub_shiftConst_le`). `σ'' = s (1 - s) (1 - 2 s)` for the sigmoid,
`-2 t (1 - t) (1 + t)` for tanh.

## Inputs
* `f` – the activation
* `k` – depth of the exponential
* `N` – number of cells
* `c` – coefficients of the fit
* `l` – lower end of the range
* `u` – upper end of the range
* `t` – a point

## Hypotheses
* `hl` – `t` is at least the lower end
* `hu` – and at most the upper one

## Conclusion
* the activation at `t` is within every replied radius of the replied, recentered polynomial
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `tanh a = 2 σ(2a) - 1` rounded outward. -/
private theorem aux_tanhEnclosure (k : ℕ) : -- --- CONCL ---
    (step_tanhEnclosure (𝕋 := 𝕋) k).Encloses Real.tanh := by -- --- PROOF ---
  have hs := sigmoidEnclosure_encloses (𝕋 := 𝕋) k
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [Real.tanh_eq_sigmoid]
  -- the argument is rounded towards the side that is bounded
  · obtain ⟨lo, hlo⟩ : ∃ lo, lo = ((sigmoidEnclosure k).enclose (addDown a a)).inf := ⟨_, rfl⟩
    have h1 : toReal lo ≤ Real.sigmoid (2 * toReal a) := hlo ▸ (hs.lo_le (addDown a a)).trans
      (Real.sigmoid_mono ((addDown_le_add a a).trans_eq (two_mul (toReal a)).symm))
    have h2 := subDown_le_sub (addDown lo lo) one
    have h3 := addDown_le_add lo lo
    rw [toReal_one] at h2
    show toReal (subDown (addDown ((sigmoidEnclosure k).enclose (addDown a a)).inf
      ((sigmoidEnclosure k).enclose (addDown a a)).inf) one) ≤ _
    rw [← hlo]
    linarith
  -- and the upper end, rounded up
  · obtain ⟨hi, hhi⟩ : ∃ hi, hi = ((sigmoidEnclosure k).enclose (addUp a a)).sup := ⟨_, rfl⟩
    have h1 : Real.sigmoid (2 * toReal a) ≤ toReal hi := hhi ▸
      (Real.sigmoid_mono ((two_mul (toReal a)).le.trans (add_le_addUp a a))).trans
        (hs.le_hi (addUp a a))
    have h2 := sub_le_subUp (addUp hi hi) one
    have h3 := add_le_addUp hi hi
    rw [toReal_one] at h2
    show _ ≤ toReal (subUp (addUp ((sigmoidEnclosure k).enclose (addUp a a)).sup
      ((sigmoidEnclosure k).enclose (addUp a a)).sup) one)
    rw [← hhi]
    linarith

/-- `σ' = σ (1 - σ)`. -/
private theorem aux_hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) x :=
  (Real.hasDerivAt_sigmoid x).congr_deriv (by rw [Real.sigmoidDeriv, Real.sigmoid_neg])

/-- `tanh' = 1 - tanh²`, from the sigmoid's. -/
private theorem aux_hasDerivAt_tanh (x : ℝ) : -- --- CONCL ---
    HasDerivAt Real.tanh (1 - Real.tanh x * Real.tanh x) x := by -- --- PROOF ---
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h := (((aux_hasDerivAt_sigmoid (2 * x)).comp x h2).const_mul 2).sub_const 1
  have e : Real.tanh = fun y => 2 * Real.sigmoid (2 * y) - 1 :=
    funext fun y => Real.tanh_eq_sigmoid y
  rw [e]
  exact HasDerivAt.congr_deriv h (by ring)

/-- The sigmoid's second derivative over a cell. -/
private theorem aux_sigmoidSecond (k : ℕ) (a b : 𝕋) (x : ℝ) (ha : toReal a ≤ x)
    (hb : x ≤ toReal b) : -- --- CONCL ---
    Taylm.IsInRange (step_sigmoidSecond k a b)
      (Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)) := by -- --- PROOF ---
  have hs := sigmoidEnclosure_encloses (𝕋 := 𝕋) k
  have h1 : toReal ((sigmoidEnclosure k).enclose a).inf ≤ Real.sigmoid x :=
    (hs.lo_le a).trans (Real.sigmoid_mono ha)
  have h2 : Real.sigmoid x ≤ toReal ((sigmoidEnclosure k).enclose b).sup :=
    (Real.sigmoid_mono hb).trans (hs.le_hi b)
  -- the three factors, then their products
  refine Taylm.rangeMul_mem (Taylm.rangeMul_mem ⟨h1, h2⟩ ⟨?_, ?_⟩) ⟨?_, ?_⟩
  · refine (subDown_le_sub _ _).trans ?_
    rw [toReal_one]
    linarith
  · refine le_trans ?_ (sub_le_subUp _ _)
    rw [toReal_one]
    linarith
  · refine (subDown_le_sub _ _).trans ?_
    have := add_le_addUp ((sigmoidEnclosure k).enclose b).sup
      ((sigmoidEnclosure (𝕋 := 𝕋) k).enclose b).sup
    rw [toReal_one]
    linarith
  · refine le_trans ?_ (sub_le_subUp _ _)
    have := addDown_le_add ((sigmoidEnclosure k).enclose a).inf
      ((sigmoidEnclosure (𝕋 := 𝕋) k).enclose a).inf
    rw [toReal_one]
    linarith

/-- `tanh`'s second derivative over a cell. -/
private theorem aux_tanhSecond (k : ℕ) (a b : 𝕋) (x : ℝ) (ha : toReal a ≤ x)
    (hb : x ≤ toReal b) : -- --- CONCL ---
    Taylm.IsInRange (step_tanhSecond k a b)
      (-2 * (Real.tanh x * (1 - Real.tanh x) * (1 + Real.tanh x))) := by -- --- PROOF ---
  have hs := aux_tanhEnclosure (𝕋 := 𝕋) k
  have mono : ∀ {p q : ℝ}, p ≤ q → Real.tanh p ≤ Real.tanh q := fun h => by
    rw [Real.tanh_eq_sigmoid, Real.tanh_eq_sigmoid]
    have := Real.sigmoid_mono (mul_le_mul_of_nonneg_left h (zero_le_two (α := ℝ)))
    linarith
  have h1 : toReal ((step_tanhEnclosure k).enclose a).inf ≤ Real.tanh x :=
    (hs.lo_le a).trans (mono ha)
  have h2 : Real.tanh x ≤ toReal ((step_tanhEnclosure k).enclose b).sup :=
    (mono hb).trans (hs.le_hi b)
  -- `-2` as a range, then the three factors
  refine Taylm.rangeMul_mem ⟨?_, ?_⟩
    (Taylm.rangeMul_mem (Taylm.rangeMul_mem ⟨h1, h2⟩ ⟨?_, ?_⟩) ⟨?_, ?_⟩)
  · have := add_le_addUp (one : 𝕋) one
    rw [toReal_neg]
    rw [toReal_one] at this
    linarith
  · have := addDown_le_add (one : 𝕋) one
    rw [toReal_neg]
    rw [toReal_one] at this
    linarith
  -- `1 - t`
  · refine (subDown_le_sub _ _).trans ?_
    rw [toReal_one]
    linarith
  · refine le_trans ?_ (sub_le_subUp _ _)
    rw [toReal_one]
    linarith
  -- `1 + t`
  · refine (addDown_le_add _ _).trans ?_
    rw [toReal_one]
    linarith
  · refine le_trans ?_ (add_le_addUp _ _)
    rw [toReal_one]
    linarith

/-- The ReLU's bracket holds on the range. -/
private theorem aux_relu {N : ℕ} {c : Fin (n + 1) → 𝕋} {l u lo hi : 𝕋}
    (h : step_reluBracket N c l u = some (lo, hi)) {t : ℝ} (hl : toReal l ≤ t)
    (hu : t ≤ toReal u) : -- --- CONCL ---
    toReal lo ≤ max t 0 - Real.evalPoly (fun k => toReal (c k)) t ∧
      max t 0 - Real.evalPoly (fun k => toReal (c k)) t ≤ toReal hi := by -- --- PROOF ---
  have flat : ∀ (a b : 𝕋) (x : ℝ), toReal a ≤ x → x ≤ toReal b →
      Taylm.IsInRange (⟨zero, zero⟩ : Interval 𝕋) 0 := fun _ _ _ _ _ => by
    simp [Taylm.IsInRange, toReal_zero]
  have hz : (⟨fun _ => ⟨zero, zero⟩⟩ : Enclosure 𝕋).Encloses fun _ => (0 : ℝ) :=
    ⟨fun _ => toReal_zero.le, fun _ => toReal_zero.ge⟩
  have hi' : (⟨fun a => ⟨a, a⟩⟩ : Enclosure 𝕋).Encloses fun x => x :=
    ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  -- a point at most zero lies on the flat piece, one at least zero on the rising one
  have low : ∀ {a b lo hi : 𝕋}, polyCellBracket ⟨fun _ => ⟨zero, zero⟩⟩
        (fun _ _ => ⟨zero, zero⟩) c N a b = some (lo, hi) → toReal a ≤ t → t ≤ toReal b → t ≤ 0 →
      toReal lo ≤ max t 0 - Real.evalPoly (fun k => toReal (c k)) t ∧
        max t 0 - Real.evalPoly (fun k => toReal (c k)) t ≤ toReal hi := fun h ha hb ht => by
    rw [max_eq_right ht]
    refine polyCellBracket_encloses (σ := fun _ => 0) (σ' := fun _ => 0) (σ'' := fun _ => 0)
      (fun x => hasDerivAt_const x 0) (fun x => hasDerivAt_const x 0) hz flat ha hb _ h
  -- the rising piece
  have high : ∀ {a b lo hi : 𝕋}, polyCellBracket ⟨fun a => ⟨a, a⟩⟩ (fun _ _ => ⟨zero, zero⟩)
        c N a b = some (lo, hi) → toReal a ≤ t → t ≤ toReal b → 0 ≤ t →
      toReal lo ≤ max t 0 - Real.evalPoly (fun k => toReal (c k)) t ∧
        max t 0 - Real.evalPoly (fun k => toReal (c k)) t ≤ toReal hi := fun h ha hb ht => by
    rw [max_eq_left ht]
    refine polyCellBracket_encloses (σ := fun x => x) (σ' := fun _ => 1) (σ'' := fun _ => 0)
      (fun x => hasDerivAt_id x) (fun x => hasDerivAt_const x 1) hi' flat ha hb _ h
  unfold step_reluBracket at h
  dsimp only at h
  split at h
  case isTrue hu0 =>
    have h0 := toReal_le_of_le hu0
    rw [toReal_zero] at h0
    exact low h hl hu (hu.trans h0)
  split at h
  case isTrue hl0 =>
    have h0 := toReal_le_of_le hl0
    rw [toReal_zero] at h0
    exact high h hl hu (h0.trans hl)
  -- both pieces, their hull
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rw [toReal_minimum, toReal_maximum]
  rcases le_total t 0 with ht | ht
  · have b := low hx hl (ht.trans toReal_zero.ge) ht
    exact ⟨(min_le_left _ _).trans b.1, b.2.trans (le_max_left _ _)⟩
  · have b := high hy (toReal_zero.le.trans ht) hu ht
    exact ⟨(min_le_right _ _).trans b.1, b.2.trans (le_max_right _ _)⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem polyErrorFit_encloses {f : ActivationName} {k N : ℕ} {c : Fin (n + 1) → 𝕋} {l u : 𝕋}
    {t : ℝ} (hl : toReal l ≤ t) (hu : t ≤ toReal u) : -- --- CONCL ---
    ∀ r ∈ polyErrorFit f k N c l u,
      |f.fn t - Real.evalPoly (fun j => toReal (r.1 j)) t| ≤ toReal r.2 := by -- --- PROOF ---
  rintro ⟨c', d⟩ (h : polyErrorFit f k N c l u = some (c', d))
  unfold polyErrorFit at h
  obtain ⟨⟨lo, hi⟩, hb, e⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have key : toReal lo ≤ f.fn t - Real.evalPoly (fun j => toReal (c j)) t ∧
      f.fn t - Real.evalPoly (fun j => toReal (c j)) t ≤ toReal hi := by
    -- the activation's two derivatives, or the ReLU's two pieces
    cases f with
    | relu => exact aux_relu hb hl hu
    | sigmoid =>
      refine polyCellBracket_encloses
        (σ' := fun x => Real.sigmoid x * (1 - Real.sigmoid x))
        (σ'' := fun x => Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x))
        aux_hasDerivAt_sigmoid (fun x => ?_) (sigmoidEnclosure_encloses k)
        (aux_sigmoidSecond k) hl hu _ hb
      have hs := aux_hasDerivAt_sigmoid x
      exact HasDerivAt.congr_deriv (hs.mul (hs.const_sub 1)) (by ring)
    | tanh =>
      refine polyCellBracket_encloses (σ' := fun x => 1 - Real.tanh x * Real.tanh x)
        (σ'' := fun x => -2 * (Real.tanh x * (1 - Real.tanh x) * (1 + Real.tanh x)))
        aux_hasDerivAt_tanh (fun x => ?_) (aux_tanhEnclosure k) (aux_tanhSecond k) hl hu _ hb
      have ht := aux_hasDerivAt_tanh x
      exact HasDerivAt.congr_deriv ((ht.mul ht).const_sub 1) (by ring)
    | _ => exact nomatch hb
  exact abs_sub_shiftConst_le c key.1 key.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
