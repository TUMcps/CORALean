module

public import CORALean.NN.Layers.Operations.ProductPlane
public import CORALean.NN.Layers.Theorems.Basic

@[expose] public section

/-!
# A plane between a product's line and McCormick's planes holds

`(a - l_a)(b - l_b) ≥ 0` and the three products like it give McCormick's planes on the bounds, and
a convex mix of planes that hold is one. The stored slopes lie within their two roundings of the
mix's, which costs at most that gap times the operand's largest magnitude; the offset is rounded
outward and pays the gaps, and the margin is not negative.

## Inputs
* `w` – the margin's factor
* `up` – whether the plane is above `a b`
* `mix` – the part of McCormick's planes
* `side` – the part of the first of them
* `la` – lower bound of `a`
* `ua` – upper bound of `a`
* `lb` – lower bound of `b`
* `ub` – upper bound of `b`
* `za` – slope in `a` of the plane that holds
* `zb` – its slope in `b`
* `zo` – its offset
* `a` – the first operand
* `b` – the second operand

## Hypotheses
* `hw` – the margin's factor is not negative
* `hla` – `a` is at least its lower bound
* `hua` – `a` is at most its upper bound
* `hlb` – `b` is at least its lower bound
* `hub` – `b` is at most its upper bound
* `hz` – the plane `z_a a + z_b b + z_o` holds on the asked side

## Conclusion
* the mixed plane is above `a b` where `up`, below it else
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The two roundings of the mix enclose the real one at every value between those stored. -/
private theorem aux_blend {g t : 𝕋} (hg : 0 ≤ toReal g) (ht : 0 ≤ toReal t) (ht1 : toReal t ≤ 1)
    (z p₁ p₂ p₁' p₂' : 𝕋) {x₁ x₂ : ℝ} (h₁ : toReal p₁ ≤ x₁) (h₂ : toReal p₂ ≤ x₂)
    (h₁' : x₁ ≤ toReal p₁') (h₂' : x₂ ≤ toReal p₂') : -- --- CONCL ---
    let m := toReal z + toReal g * (x₂ + toReal t * (x₁ - x₂) - toReal z)
    toReal (step_blendDown g t z p₁ p₂) ≤ m ∧
      m ≤ toReal (step_blendUp g t z p₁' p₂') := by -- --- PROOF ---
  intro m
  constructor
  · -- each step rounded down, `g` and `t` not negative
    unfold step_blendDown
    have a1 := subDown_le_sub p₁ p₂
    have a2 := mulDown_le_mul t (subDown p₁ p₂)
    have a3 := addDown_le_add p₂ (mulDown t (subDown p₁ p₂))
    have a4 := subDown_le_sub (addDown p₂ (mulDown t (subDown p₁ p₂))) z
    have a5 := mulDown_le_mul g (subDown (addDown p₂ (mulDown t (subDown p₁ p₂))) z)
    have a6 := addDown_le_add z (mulDown g (subDown (addDown p₂ (mulDown t (subDown p₁ p₂))) z))
    have b1 := mul_le_mul_of_nonneg_left a1 ht
    have b2 : toReal p₂ + toReal t * (toReal p₁ - toReal p₂) ≤ x₂ + toReal t * (x₁ - x₂) := by
      nlinarith
    have b3 := mul_le_mul_of_nonneg_left (a4.trans (by linarith :
      _ ≤ x₂ + toReal t * (x₁ - x₂) - toReal z)) hg
    linarith
  · -- the mirror, rounded up
    unfold step_blendUp
    have a1 := sub_le_subUp p₁' p₂'
    have a2 := mul_le_mulUp t (subUp p₁' p₂')
    have a3 := add_le_addUp p₂' (mulUp t (subUp p₁' p₂'))
    have a4 := sub_le_subUp (addUp p₂' (mulUp t (subUp p₁' p₂'))) z
    have a5 := mul_le_mulUp g (subUp (addUp p₂' (mulUp t (subUp p₁' p₂'))) z)
    have a6 := add_le_addUp z (mulUp g (subUp (addUp p₂' (mulUp t (subUp p₁' p₂'))) z))
    have b1 := mul_le_mul_of_nonneg_left a1 ht
    have b2 : x₂ + toReal t * (x₁ - x₂) ≤ toReal p₂' + toReal t * (toReal p₁' - toReal p₂') := by
      nlinarith
    have b3 := mul_le_mul_of_nonneg_left ((by linarith :
      x₂ + toReal t * (x₁ - x₂) - toReal z ≤ _).trans a4) hg
    linarith

/-- A slope between its roundings costs at most their gap times the operand's largest magnitude. -/
private theorem aux_slope_gap {s S l u : 𝕋} {m x : ℝ} (h₁ : toReal s ≤ m) (h₂ : m ≤ toReal S)
    (hl : toReal l ≤ x) (hu : x ≤ toReal u) : -- --- CONCL ---
    |(m - toReal s) * x| ≤
      toReal (mulUp (subUp S s) (maximum (absolute l) (absolute u))) := by -- --- PROOF ---
  have hx : |x| ≤ toReal (maximum (absolute l) (absolute u)) := by
    rw [toReal_maximum, toReal_absolute, toReal_absolute]; exact abs_le_max_abs_abs hl hu
  have h := sub_le_subUp S s
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h₁)]
  exact (mul_le_mul (by linarith) hx (abs_nonneg _) (by linarith)).trans (mul_le_mulUp _ _)

/-- A mix of three values at most `y` is at most `y`. -/
private theorem aux_mix_le {g t z p₁ p₂ y : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hz : z ≤ y) (h₁ : p₁ ≤ y) (h₂ : p₂ ≤ y) : -- --- CONCL ---
    z + g * (p₂ + t * (p₁ - p₂) - z) ≤ y := by -- --- PROOF ---
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h₁ ht)
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 ht1))
  have h4 := add_le_add (mul_le_mul_of_nonneg_left hz (sub_nonneg.2 hg1))
    (mul_le_mul_of_nonneg_left h3 hg)
  linarith

/-- Stored slopes near those of a plane below `y`, at an offset that pays their gaps. -/
private theorem aux_stored_le {ma mb mo sa sb so a b A B y : ℝ} (h : ma * a + mb * b + mo ≤ y)
    (ha : |(ma - sa) * a| ≤ A) (hb : |(mb - sb) * b| ≤ B) (ho : so ≤ mo - (A + B)) :
    sa * a + sb * b + so ≤ y := by
  have h1 := (abs_le.1 ha).1
  have h2 := (abs_le.1 hb).1
  linarith

/-- The mirror of `aux_stored_le`. -/
private theorem aux_le_stored {ma mb mo sa sb so a b A B y : ℝ} (h : y ≤ ma * a + mb * b + mo)
    (ha : |(ma - sa) * a| ≤ A) (hb : |(mb - sb) * b| ≤ B) (ho : mo + (A + B) ≤ so) :
    y ≤ sa * a + sb * b + so := by
  have h1 := (abs_le.1 ha).2
  have h2 := (abs_le.1 hb).2
  linarith

/-- The margin is not negative. -/
private theorem aux_margin_nonneg {w g : 𝕋} (hw : 0 ≤ toReal w) (hg : 0 ≤ toReal g)
    (la ua lb ub za zb zo : 𝕋) : -- --- CONCL ---
    0 ≤ toReal (step_planeMargin w g la ua lb ub za zb zo) := by -- --- PROOF ---
  unfold step_planeMargin
  have ha : ∀ x : 𝕋, 0 ≤ toReal (absolute x) := fun x => by
    rw [toReal_absolute]; exact abs_nonneg _
  have hadd : ∀ {x y : 𝕋}, 0 ≤ toReal x → 0 ≤ toReal y → 0 ≤ toReal (addUp x y) :=
    fun hx hy => (add_nonneg hx hy).trans (add_le_addUp _ _)
  have hmul : ∀ {x y : 𝕋}, 0 ≤ toReal x → 0 ≤ toReal y → 0 ≤ toReal (mulUp x y) :=
    fun hx hy => (mul_nonneg hx hy).trans (mul_le_mulUp _ _)
  have hwb := hadd (ha lb) (ha ub)
  exact hmul (hmul hg (hadd (hadd (hmul (hadd (ha la) (ha ua)) (hadd hwb (ha za)))
    (hmul hwb (ha zb))) (ha zo))) hw


-- =======================================  MAIN THEOREM  ======================================= --

theorem productPlane_holds {w : 𝕋} (hw : 0 ≤ toReal w) (up : Bool)
    (mix side la ua lb ub za zb zo : 𝕋) {a b : ℝ} (hla : toReal la ≤ a) (hua : a ≤ toReal ua)
    (hlb : toReal lb ≤ b) (hub : b ≤ toReal ub)
    (hz : let z := toReal za * a + toReal zb * b + toReal zo
      if up then a * b ≤ z else z ≤ a * b) : -- --- CONCL ---
    let P := productPlane w up mix side la ua lb ub za zb zo
    let v := toReal P.1 * a + toReal P.2.1 * b + toReal P.2.2
    if up then a * b ≤ v else v ≤ a * b := by -- --- PROOF ---
  have hg := clampUnit_nonneg mix
  have hg1 := clampUnit_le_one mix
  have ht := clampUnit_nonneg side
  have ht1 := clampUnit_le_one side
  set g := clampUnit mix with hgdef
  set t := clampUnit side with htdef
  have hm := aux_margin_nonneg hw hg la ua lb ub za zb zo
  cases up
  · -- below: `l_a` with `l_b`, `u_a` with `u_b`
    simp only [productPlane, Bool.false_eq_true, if_false, ← hgdef, ← htdef] at hz ⊢
    obtain ⟨a1, a2⟩ := aux_blend hg ht ht1 za lb ub lb ub le_rfl le_rfl le_rfl le_rfl
    obtain ⟨b1, b2⟩ := aux_blend hg ht ht1 zb la ua la ua le_rfl le_rfl le_rfl le_rfl
    have o1 : toReal (neg (mulUp la lb)) ≤ -(toReal la * toReal lb) := by
      rw [toReal_neg]; linarith [mul_le_mulUp la lb]
    have o2 : toReal (neg (mulUp ua ub)) ≤ -(toReal ua * toReal ub) := by
      rw [toReal_neg]; linarith [mul_le_mulUp ua ub]
    have o1' : -(toReal la * toReal lb) ≤ toReal (neg (mulDown la lb)) := by
      rw [toReal_neg]; linarith [mulDown_le_mul la lb]
    have o2' : -(toReal ua * toReal ub) ≤ toReal (neg (mulDown ua ub)) := by
      rw [toReal_neg]; linarith [mulDown_le_mul ua ub]
    have ho := (aux_blend hg ht ht1 zo _ _ _ _ o1 o2 o1' o2').1
    -- the offset pays the margin and the gaps
    set O := step_blendDown g t zo (neg (mulUp la lb)) (neg (mulUp ua ub))
    set M := step_planeMargin w g la ua lb ub za zb zo
    set Ga := mulUp (subUp (step_blendUp g t za lb ub) (step_blendDown g t za lb ub))
      (maximum (absolute la) (absolute ua))
    set Gb := mulUp (subUp (step_blendUp g t zb la ua) (step_blendDown g t zb la ua))
      (maximum (absolute lb) (absolute ub))
    have h1 := subDown_le_sub O M
    have h2 := subDown_le_sub (subDown O M) (addUp Ga Gb)
    have h3 := add_le_addUp Ga Gb
    -- the mix of the three planes holds
    refine aux_stored_le (mo := toReal zo + toReal g * (-(toReal ua * toReal ub) + toReal t *
      (-(toReal la * toReal lb) - -(toReal ua * toReal ub)) - toReal zo)) ?_
      (aux_slope_gap a1 a2 hla hua) (aux_slope_gap b1 b2 hlb hub)
      (h2.trans (by linarith))
    have m1 : toReal lb * a + toReal la * b - toReal la * toReal lb ≤ a * b := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hla) (sub_nonneg.2 hlb)]
    have m2 : toReal ub * a + toReal ua * b - toReal ua * toReal ub ≤ a * b := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hua) (sub_nonneg.2 hub)]
    refine le_of_eq_of_le ?_ (aux_mix_le hg hg1 ht ht1 hz m1 m2)
    ring
  · -- above: `l_a` with `u_b`, `u_a` with `l_b`
    simp only [productPlane, if_true, ← hgdef, ← htdef] at hz ⊢
    obtain ⟨a1, a2⟩ := aux_blend hg ht ht1 za ub lb ub lb le_rfl le_rfl le_rfl le_rfl
    obtain ⟨b1, b2⟩ := aux_blend hg ht ht1 zb la ua la ua le_rfl le_rfl le_rfl le_rfl
    have o1 : toReal (neg (mulUp la ub)) ≤ -(toReal la * toReal ub) := by
      rw [toReal_neg]; linarith [mul_le_mulUp la ub]
    have o2 : toReal (neg (mulUp ua lb)) ≤ -(toReal ua * toReal lb) := by
      rw [toReal_neg]; linarith [mul_le_mulUp ua lb]
    have o1' : -(toReal la * toReal ub) ≤ toReal (neg (mulDown la ub)) := by
      rw [toReal_neg]; linarith [mulDown_le_mul la ub]
    have o2' : -(toReal ua * toReal lb) ≤ toReal (neg (mulDown ua lb)) := by
      rw [toReal_neg]; linarith [mulDown_le_mul ua lb]
    have ho := (aux_blend hg ht ht1 zo _ _ _ _ o1 o2 o1' o2').2
    -- the offset pays the margin and the gaps
    set O := step_blendUp g t zo (neg (mulDown la ub)) (neg (mulDown ua lb))
    set M := step_planeMargin w g la ua lb ub za zb zo
    set Ga := mulUp (subUp (step_blendUp g t za ub lb) (step_blendDown g t za ub lb))
      (maximum (absolute la) (absolute ua))
    set Gb := mulUp (subUp (step_blendUp g t zb la ua) (step_blendDown g t zb la ua))
      (maximum (absolute lb) (absolute ub))
    have h1 := add_le_addUp O M
    have h2 := add_le_addUp (addUp O M) (addUp Ga Gb)
    have h3 := add_le_addUp Ga Gb
    -- the mix of the three planes holds, read at `-(a b)`
    refine aux_le_stored (mo := toReal zo + toReal g * (-(toReal ua * toReal lb) + toReal t *
      (-(toReal la * toReal ub) - -(toReal ua * toReal lb)) - toReal zo)) ?_
      (aux_slope_gap a1 a2 hla hua) (aux_slope_gap b1 b2 hlb hub)
      (le_trans (by linarith) h2)
    have m1 : a * b ≤ toReal ub * a + toReal la * b - toReal la * toReal ub := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hla) (sub_nonneg.2 hub)]
    have m2 : a * b ≤ toReal lb * a + toReal ua * b - toReal ua * toReal lb := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hua) (sub_nonneg.2 hlb)]
    refine le_of_neg_le_neg (le_of_eq_of_le ?_ (aux_mix_le hg hg1 ht ht1 (neg_le_neg hz)
      (neg_le_neg m1) (neg_le_neg m2)))
    ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
