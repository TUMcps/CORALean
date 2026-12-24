module

public import CORALean.NN.Layers.Operations.PolyCellBracket
public import CORALean.NN.Layers.Theorems.EvalPolySecondContains
public import CORALean.NN.Layers.Theorems.SampleDevLoLe
public import CORALean.NN.Layers.Theorems.LeSampleDevUp
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# `polyCellBracket` brackets the activation minus the polynomial

## Inputs
* `σ` – the activation
* `σ'` – its derivative
* `σ''` – its second derivative
* `E` – enclosure of `σ` at a point
* `S` – enclosure of `σ''` over a cell
* `c` – coefficients
* `N` – number of cells
* `l` – lower end of the range
* `u` – upper end of the range
* `t` – a point

## Hypotheses
* `hd` – `σ'` is the derivative of `σ`
* `hd'` – `σ''` that of `σ'`
* `hE` – `E` brackets `σ`
* `hS` – `S` contains `σ''` over a cell
* `hl` – `t` is at least the lower end
* `hu` – and at most the upper one

## Conclusion
* `σ t` minus the polynomial lies between the two bounds of every bracket found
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

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- A point between the ends of a list lies between two neighbours of it. -/
private theorem aux_cover {α : Type} (g : α → ℝ) {t : ℝ} (z : α) : -- --- CONCL ---
    ∀ (L : List α) (a : α), g a ≤ t → t ≤ g z →
      ∃ p ∈ (a :: (L ++ [z])).zip (L ++ [z]), g p.1 ≤ t ∧ t ≤ g p.2 := by -- --- PROOF ---
  intro L
  induction L with
  | nil => exact fun a ha hz => ⟨(a, z), by simp, ha, hz⟩
  | cons b L ih =>
    intro a ha hz
    -- the first cell, or one further on
    by_cases hb : t ≤ g b
    · exact ⟨(a, b), by simp, ha, hb⟩
    · obtain ⟨p, hp, h⟩ := ih b (le_of_not_ge hb) hz
      exact ⟨p, by
        rw [List.cons_append, List.zip_cons_cons]
        exact List.mem_cons_of_mem _ hp, h⟩

/-- The hull of the cells' bounds covers each cell's. -/
private theorem aux_hull (cells : List (Bool × 𝕋 × 𝕋)) (d : 𝕋 × 𝕋) : -- --- CONCL ---
    let r := cells.foldr (fun x r => (minimum x.2.1 r.1, maximum x.2.2 r.2)) d
    (toReal r.1 ≤ toReal d.1 ∧ toReal d.2 ≤ toReal r.2) ∧
      ∀ x ∈ cells, toReal r.1 ≤ toReal x.2.1 ∧ toReal x.2.2 ≤ toReal r.2 := by -- --- PROOF ---
  induction cells with
  | nil => exact ⟨⟨le_rfl, le_rfl⟩, by simp⟩
  | cons y cells ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih
    -- one more cell widens the hull
    simp only [List.foldr_cons, toReal_minimum, toReal_maximum, List.mem_cons]
    refine ⟨⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩, ?_⟩
    rintro x (rfl | hx)
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (h3 x hx).1, (h3 x hx).2.trans (le_max_right _ _)⟩

/-- The share of the curvature, rounded up. -/
private theorem aux_share {a b M : 𝕋} (hab : toReal a ≤ toReal b)
    (hM : 0 ≤ toReal M) : -- --- CONCL ---
    (toReal b - toReal a) ^ 2 / 8 * toReal M ≤ toReal (mulUp
      (mulUp (mulUp (subUp b a) (subUp b a)) (half (half (half one)))) M) := by -- --- PROOF ---
  have hw := sub_le_subUp b a
  have h0 : 0 ≤ toReal b - toReal a := sub_nonneg.2 hab
  have h8 : toReal (half (half (half (one : 𝕋)))) = 1 / 8 := by
    simp only [toReal_half, toReal_one]
    ring
  refine le_trans ?_ (mul_le_mulUp _ _)
  refine mul_le_mul_of_nonneg_right ?_ hM
  refine le_trans ?_ (mul_le_mulUp _ _)
  rw [h8, mul_one_div]
  have hsq : (toReal b - toReal a) ^ 2 ≤ toReal (subUp b a) * toReal (subUp b a) := by
    rw [sq]
    exact mul_le_mul hw hw h0 (h0.trans hw)
  exact div_le_div_of_nonneg_right (hsq.trans (mul_le_mulUp _ _)) (by norm_num)

/-- Three zeros of `g` minus a parabola give a point of curvature twice its coefficient. -/
private theorem aux_rolle {g g1 g2 : ℝ → ℝ} {a x b s d K : ℝ} (hg : ∀ y, HasDerivAt g (g1 y) y)
    (hg1 : ∀ y, HasDerivAt g1 (g2 y) y) (hax : a < x) (hxb : x < b)
    (hφa : g a - (d + s * (a - a)) - K * ((a - a) * (a - b)) = 0)
    (hφx : g x - (d + s * (x - a)) - K * ((x - a) * (x - b)) = 0)
    (hφb : g b - (d + s * (b - a)) - K * ((b - a) * (b - b)) = 0) : -- --- CONCL ---
    ∃ w, a < w ∧ w < b ∧ g2 w = 2 * K := by -- --- PROOF ---
  set φ := fun t => g t - (d + s * (t - a)) - K * ((t - a) * (t - b)) with hφ
  have hdf : ∀ t, HasDerivAt φ (g1 t - s - K * ((t - b) + (t - a))) t := fun t => by
    have h1 : HasDerivAt (fun t => t - a) 1 t := (hasDerivAt_id t).sub_const a
    have h3 : HasDerivAt (fun t => t - b) 1 t := (hasDerivAt_id t).sub_const b
    have h : HasDerivAt φ (g1 t - s * 1 - K * (1 * (t - b) + (t - a) * 1)) t :=
      ((hg t).sub ((h1.const_mul s).const_add d)).sub ((h1.mul h3).const_mul K)
    exact HasDerivAt.congr_deriv h (by ring)
  -- Rolle on both halves, then on the derivative
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun t => (hdf t).continuousAt
  obtain ⟨y, hy, hy0⟩ := exists_hasDerivAt_eq_zero hax hcont.continuousOn (hφa.trans hφx.symm)
    fun t _ => hdf t
  obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero hxb hcont.continuousOn (hφx.trans hφb.symm)
    fun t _ => hdf t
  have hdd : ∀ t, HasDerivAt (fun t => g1 t - s - K * ((t - b) + (t - a))) (g2 t - 2 * K) t :=
    fun t => by
      have h1 : HasDerivAt (fun t => t - a) 1 t := (hasDerivAt_id t).sub_const a
      have h3 : HasDerivAt (fun t => t - b) 1 t := (hasDerivAt_id t).sub_const b
      have h : HasDerivAt (fun t => g1 t - s - K * ((t - b) + (t - a)))
          (g2 t - K * (1 + 1)) t := ((hg1 t).sub_const s).sub ((h3.add h1).const_mul K)
      exact HasDerivAt.congr_deriv h (by ring)
  obtain ⟨w, hw, hw0⟩ := exists_hasDerivAt_eq_zero (hy.2.trans hz.1)
    (continuous_iff_continuousAt.2 fun t => (hdd t).continuousAt).continuousOn
    (hy0.trans hz0.symm) fun t _ => hdd t
  exact ⟨w, hy.1.trans hw.1, hw.2.trans hz.2, by linarith⟩

/-- The chord lies between the ends' values. -/
private theorem aux_chord {a b x ga gb : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hab : a < b) : -- --- CONCL ---
    min ga gb ≤ ga + (gb - ga) / (b - a) * (x - a) ∧
      ga + (gb - ga) / (b - a) * (x - a) ≤ max ga gb := by -- --- PROOF ---
  have hab' : 0 < b - a := by linarith
  have e : (gb - ga) / (b - a) * (x - a) = (gb - ga) * ((x - a) / (b - a)) := by ring
  have h0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hab'.le
  have h1 : 0 ≤ 1 - (x - a) / (b - a) := sub_nonneg.2 ((div_le_one hab').2 (by linarith))
  have c : ga + (gb - ga) * ((x - a) / (b - a))
      = (1 - (x - a) / (b - a)) * ga + (x - a) / (b - a) * gb := by ring
  rw [e, c]
  generalize (x - a) / (b - a) = t at h0 h1 ⊢
  have l1 := mul_le_mul_of_nonneg_left (min_le_left ga gb) h1
  have l2 := mul_le_mul_of_nonneg_left (min_le_right ga gb) h0
  have u1 := mul_le_mul_of_nonneg_left (le_max_left ga gb) h1
  have u2 := mul_le_mul_of_nonneg_left (le_max_right ga gb) h0
  exact ⟨by linarith, by linarith⟩


/-- The error of linear interpolation: the curvature's share above and below the ends. -/
private theorem aux_interpolation {g g1 g2 : ℝ → ℝ} {a b x lo hi : ℝ}
    (hg : ∀ y, HasDerivAt g (g1 y) y) (hg1 : ∀ y, HasDerivAt g1 (g2 y) y) (hax : a ≤ x)
    (hxb : x ≤ b) (h2 : ∀ y, a ≤ y → y ≤ b → lo ≤ g2 y ∧ g2 y ≤ hi) : -- --- CONCL ---
    min (g a) (g b) - (b - a) ^ 2 / 8 * max hi 0 ≤ g x ∧
      g x ≤ max (g a) (g b) + (b - a) ^ 2 / 8 * max (-lo) 0 := by -- --- PROOF ---
  have h8 : 0 ≤ (b - a) ^ 2 / 8 := by positivity
  have hhi : 0 ≤ (b - a) ^ 2 / 8 * max hi 0 := mul_nonneg h8 (le_max_right _ _)
  have hlo : 0 ≤ (b - a) ^ 2 / 8 * max (-lo) 0 := mul_nonneg h8 (le_max_right _ _)
  -- at an end nothing is interpolated
  rcases eq_or_lt_of_le hax with rfl | hax'
  · exact ⟨(sub_le_self _ hhi).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_add_of_nonneg_right hlo)⟩
  rcases eq_or_lt_of_le hxb with rfl | hxb'
  · exact ⟨(sub_le_self _ hhi).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_add_of_nonneg_right hlo)⟩
  have hab : a < b := hax'.trans hxb'
  -- the chord, and the parabola through the three points
  have hq : (x - a) * (x - b) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  obtain ⟨s, hs⟩ : ∃ s, s = (g b - g a) / (b - a) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (g x - (g a + s * (x - a))) / ((x - a) * (x - b)) := ⟨_, rfl⟩
  have hKx : K * ((x - a) * (x - b)) = g x - (g a + s * (x - a)) := by
    rw [hK, div_mul_cancel₀ _ hq.ne]
  have hsab : s * (b - a) = g b - g a := by
    rw [hs, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
  obtain ⟨w, hwa, hwb, hw⟩ := aux_rolle (s := s) (d := g a) (K := K) hg hg1 hax' hxb'
    (by ring) (by linear_combination -hKx) (by linear_combination -hsab)
  -- the curvature there is twice the parabola's coefficient
  obtain ⟨h2l, h2u⟩ := h2 w hwa.le hwb.le
  have hKl : lo / 2 ≤ K := by linarith
  have hKu : K ≤ hi / 2 := by linarith
  have hQ : -((x - a) * (x - b)) ≤ (b - a) ^ 2 / 4 := by
    linear_combination (1 / 4 : ℝ) * sq_nonneg (2 * x - a - b)
  have hL := aux_chord (ga := g a) (gb := g b) hax hxb hab
  rw [← hs] at hL
  have hhi2 : K * -((x - a) * (x - b)) ≤ max hi 0 / 2 * ((b - a) ^ 2 / 4) :=
    mul_le_mul (by linarith [le_max_left hi 0]) hQ (by linarith)
      (div_nonneg (le_max_right _ _) two_pos.le)
  have hlo2 : -K * -((x - a) * (x - b)) ≤ max (-lo) 0 / 2 * ((b - a) ^ 2 / 4) :=
    mul_le_mul (by linarith [le_max_left (-lo) 0]) hQ (by linarith)
      (div_nonneg (le_max_right _ _) two_pos.le)
  obtain ⟨hLl, hLu⟩ := hL
  exact ⟨by linarith, by linarith⟩

/-- One cell's bounds hold on the cell. -/
private theorem aux_cell {σ σ' σ'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt σ (σ' x) x)
    (hd' : ∀ x, HasDerivAt σ' (σ'' x) x) {E : Enclosure 𝕋} (hE : E.Encloses σ)
    {S : 𝕋 → 𝕋 → Interval 𝕋}
    (hS : ∀ a b x, toReal a ≤ x → x ≤ toReal b → Taylm.IsInRange (S a b) (σ'' x))
    (c : Fin (n + 1) → 𝕋) (a b : 𝕋) {t : ℝ} (ha : toReal a ≤ t)
    (hb : t ≤ toReal b) : -- --- CONCL ---
    toReal (step_cell E S c a b).2.1 ≤ σ t - Real.evalPoly (fun k => toReal (c k)) t ∧
      σ t - Real.evalPoly (fun k => toReal (c k)) t
        ≤ toReal (step_cell E S c a b).2.2 := by -- --- PROOF ---
  obtain ⟨p1, p2, h1, h2, hm⟩ := evalPolySecond_contains c ⟨a, b⟩
  simp only [step_cell]
  set P := evalPolySecond c ⟨a, b⟩ with hP
  set lo2 := subDown (S a b).inf P.sup with hlo2
  set hi2 := subUp (S a b).sup P.inf with hhi2
  -- the curvature of the difference over the cell
  have hG : ∀ y, toReal a ≤ y → y ≤ toReal b →
      toReal lo2 ≤ σ'' y - p2 y ∧ σ'' y - p2 y ≤ toReal hi2 := by
    intro y hy hy'
    have s := hS a b y hy hy'
    have p := hm y ⟨hy, hy'⟩
    exact ⟨(subDown_le_sub _ _).trans (sub_le_sub s.1 p.2),
      (sub_le_sub s.2 p.1).trans (sub_le_subUp _ _)⟩
  have h := aux_interpolation
    (g := fun y => σ y - Real.evalPoly (fun k => toReal (c k)) y)
    (g1 := fun y => σ' y - p1 y) (g2 := fun y => σ'' y - p2 y)
    (fun y => (hd y).sub (h1 y)) (fun y => (hd' y).sub (h2 y)) ha hb hG
  have hab := ha.trans hb
  have e1 : max (toReal hi2) 0 = toReal (maximum hi2 zero) := by
    rw [toReal_maximum, toReal_zero]
  have e2 : max (-toReal lo2) 0 = toReal (maximum (neg lo2) zero) := by
    rw [toReal_maximum, toReal_neg, toReal_zero]
  have m1 := aux_share (M := maximum hi2 zero) hab (e1 ▸ le_max_right _ _)
  have m2 := aux_share (M := maximum (neg lo2) zero) hab (e2 ▸ le_max_right _ _)
  rw [e1, e2] at h
  -- the ends, rounded outward
  refine ⟨le_trans ?_ h.1, h.2.trans (le_trans ?_ (add_le_addUp _ _))⟩
  · refine (subDown_le_sub _ _).trans (sub_le_sub ?_ m1)
    rw [toReal_minimum]
    exact min_le_min (sampleDevLo_le hE c a) (sampleDevLo_le hE c b)
  · refine add_le_add ?_ m2
    rw [toReal_maximum]
    exact max_le_max (le_sampleDevUp hE c a) (le_sampleDevUp hE c b)


-- =======================================  MAIN THEOREM  ======================================= --

theorem polyCellBracket_encloses {σ σ' σ'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt σ (σ' x) x)
    (hd' : ∀ x, HasDerivAt σ' (σ'' x) x) {E : Enclosure 𝕋} (hE : E.Encloses σ)
    {S : 𝕋 → 𝕋 → Interval 𝕋}
    (hS : ∀ a b x, toReal a ≤ x → x ≤ toReal b → Taylm.IsInRange (S a b) (σ'' x))
    {c : Fin (n + 1) → 𝕋} {N : ℕ} {l u : 𝕋} {t : ℝ} (hl : toReal l ≤ t)
    (hu : t ≤ toReal u) : -- --- CONCL ---
    ∀ r ∈ polyCellBracket E S c N l u,
      toReal r.1 ≤ σ t - Real.evalPoly (fun k => toReal (c k)) t ∧
        σ t - Real.evalPoly (fun k => toReal (c k)) t ≤ toReal r.2 := by -- --- PROOF ---
  -- the borders run from `l` to `u`
  rintro ⟨lo, hi⟩ (h : polyCellBracket E S c N l u = some (lo, hi))
  obtain ⟨L, hL⟩ : ∃ L, step_borders N l u = l :: (L ++ [u]) := by
    obtain ⟨M, hM⟩ : ∃ M, max N 1 = M + 1 := ⟨max N 1 - 1, by omega⟩
    unfold step_borders
    dsimp only
    rw [hM]
    exact ⟨_, rfl⟩
  obtain ⟨p, hp, ha, hb⟩ := aux_cover toReal u L l hl hu
  have hcell := aux_cell hd hd' hE hS c p.1 p.2 ha hb
  have hmem : step_cell E S c p.1 p.2 ∈
      ((step_borders N l u).zip (step_borders N l u).tail).map
        fun q => step_cell E S c q.1 q.2 := by
    rw [hL]
    exact List.mem_map_of_mem hp
  unfold polyCellBracket at h
  dsimp only at h
  revert h hmem
  generalize ((step_borders N l u).zip (step_borders N l u).tail).map
    (fun q => step_cell E S c q.1 q.2) = cells
  -- the hull of the cells holds the point's cell
  cases cells with
  | nil => exact fun _ h => nomatch h
  | cons d cells =>
    intro h hmem
    dsimp only at h
    split at h
    case isFalse => exact nomatch h
    have hr := aux_hull cells d.2
    have e := Option.some.inj h
    rw [e] at hr
    rcases List.mem_cons.1 hmem with hq | hq
    · rw [hq] at hcell
      exact ⟨hr.1.1.trans hcell.1, hcell.2.trans hr.1.2⟩
    · exact ⟨(hr.2 _ hq).1.trans hcell.1, hcell.2.trans (hr.2 _ hq).2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
