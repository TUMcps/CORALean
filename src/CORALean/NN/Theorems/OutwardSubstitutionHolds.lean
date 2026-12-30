module

public import CORALean.Global.Float.SumTreeErrorUniv

@[expose] public section

/-!
# The computed substitution of a split neuron's factor is a few roundings off

A node of the search on affine forms replaces the factor `e` of a split ReLU by its form of the
neuron's input `z`: `-(1 + (a / h) z)` on the inactive side and `((1 - a) z - h) / h` on the active
side. A row's term `d e` is then `ρ z + σ₀`, and `ρ (z - c) + σ` with the center `c` of `z` and the
shift `σ = ρ c + σ₀`. The computed coefficient `r` and shift `s` miss `ρ` and `σ` by a few roundings
of their sizes, weighted as the bound of a node (`outwardAffineNode_le`) asks for, also where the
quotient is flushed to zero.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `a` – slope of the neuron's line
* `h` – half offset of the line
* `c` – center of the neuron's input
* `d` – coefficient of the neuron's factor in the row
* `Z` – size by which the coefficient's error counts
* `q₀` – computed quotient `a / h`
* `m₀` – computed product of it and the center
* `o₀` – computed sum of 1 and it
* `r₀` – computed coefficient, inactive side
* `s₀` – computed shift, inactive side
* `g` – computed difference `1 - a`
* `q₁` – computed quotient `g / h`
* `m₁` – computed product of it and the center
* `o₁` – computed difference of it and 1
* `r₁` – computed coefficient, active side
* `s₁` – computed shift, active side

## Hypotheses
* `hu` – the relative error is not negative
* `hu1` – the relative error is small
* `hη` – the absolute error is not negative
* `hηu` – it is at most the relative one
* `hcZ` – the size is at least the center's
* `hZ` – what a flushed quotient loses at this size is at most a rounding
* `hq₀` – `q₀` is rounded
* `hm₀` – `m₀` is rounded
* `ho₀` – `o₀` is rounded, without underflow
* `hs₀` – `s₀` is rounded
* `hr₀` – `r₀` is rounded, without underflow
* `hg` – `g` is rounded, without underflow
* `hq₁` – `q₁` is rounded
* `hm₁` – `m₁` is rounded
* `ho₁` – `o₁` is rounded, without underflow
* `hs₁` – `s₁` is rounded
* `hr₁` – `r₁` is rounded, without underflow

## Conclusion
* on both sides the errors of the coefficient, times the size, and of the shift are at most
  `16 u (|s| + |r| Z + |d|) + 8 η`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One side of a split: the computed `r` and `s` from the computed quotient. -/
private theorem aux_side {u η q Q m o r s c d κ Z : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1024)
    (hη : 0 ≤ η) (hηu : η ≤ u) (hcZ : |c| ≤ Z) (hZ : η * Z ≤ u)
    (hQ : |Q - q| ≤ 3 * u * |q| + η) (hr : |r - Q * d| ≤ u * |Q * d|)
    (hm : |m - Q * c| ≤ u * |Q * c| + η) (ho : |o - (m + κ)| ≤ u * |m + κ|)
    (hs : |s - o * d| ≤ u * |o * d| + η) : -- --- CONCL ---
    |r - q * d| * Z + |s - (q * c + κ) * d|
      ≤ 16 * u * (|s| + |r| * Z + |d|) + 8 * η := by -- --- PROOF ---
  have Z0 : 0 ≤ Z := (abs_nonneg c).trans hcZ
  have D0 := abs_nonneg d
  rw [abs_mul] at hr
  -- the two exact errors
  have h1 : |r - q * d| ≤ u * (|Q| * |d|) + (3 * u * |q| + η) * |d| := by
    have h := abs_sub_le r (Q * d) (q * d)
    rw [← sub_mul, abs_mul (Q - q)] at h
    linarith [mul_le_mul_of_nonneg_right hQ D0]
  have h2 : |s - (q * c + κ) * d| ≤ |s - o * d| + |o - (m + κ)| * |d| + |m - Q * c| * |d|
      + |Q - q| * |c| * |d| := by
    have e : s - (q * c + κ) * d = (s - o * d) + (o - (m + κ)) * d + (m - Q * c) * d
        + (Q - q) * c * d := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_add_three _ _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
    · rw [abs_mul (o - (m + κ)), abs_mul (m - Q * c)]
    · rw [abs_mul, abs_mul]
  -- the computed sizes against the exact ones
  have hR : (1 - u) * (|Q| * |d|) ≤ |r| := by
    have h := abs_sub_abs_le_abs_sub (Q * d) r
    rw [abs_sub_comm, abs_mul] at h
    linarith
  have hq : (1 - 3 * u) * (|q| * |d|) ≤ |Q| * |d| + η * |d| := by
    have h := abs_sub_abs_le_abs_sub q Q
    rw [abs_sub_comm] at h
    have := mul_le_mul_of_nonneg_right (by linarith : (1 - 3 * u) * |q| ≤ |Q| + η) D0
    linarith
  have hO : (1 - u) * |o * d| ≤ |s| + η := by
    have h := abs_sub_abs_le_abs_sub (o * d) s
    rw [abs_sub_comm] at h
    linarith
  have hM : (1 - u) * (|m + κ| * |d|) ≤ |o * d| := by
    have h := abs_sub_abs_le_abs_sub (m + κ) o
    rw [abs_sub_comm] at h
    have := mul_le_mul_of_nonneg_right (by linarith : (1 - u) * |m + κ| ≤ |o|) D0
    rw [abs_mul o]
    linarith
  -- the error of the shift, its four steps one by one
  have h3 : |s - (q * c + κ) * d| ≤ u * |o * d| + η + u * (|m + κ| * |d|)
      + u * (|Q| * |d|) * Z + η * |d| + 3 * u * (|q| * |d|) * Z + u * |d| := by
    have a := mul_le_mul_of_nonneg_right ho D0
    have b := mul_le_mul_of_nonneg_right hm D0
    rw [abs_mul Q] at b
    have b' := mul_le_mul_of_nonneg_left hcZ
      (mul_nonneg hu (mul_nonneg (abs_nonneg Q) D0))
    have e := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hQ (abs_nonneg c)) D0
    have e1 := mul_le_mul_of_nonneg_left hcZ
      (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 3 * u) (abs_nonneg q)) D0)
    have e2 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hcZ hη).trans hZ) D0
    linarith
  have h4 : |r - q * d| * Z ≤ u * (|Q| * |d|) * Z + 3 * u * (|q| * |d|) * Z + u * |d| := by
    have a := mul_le_mul_of_nonneg_right h1 Z0
    have b := mul_le_mul_of_nonneg_right hZ D0
    linarith
  -- the exact sizes in the computed ones
  have R0 : 0 ≤ |Q| * |d| := mul_nonneg (abs_nonneg _) D0
  have qd0 : 0 ≤ |q| * |d| := mul_nonneg (abs_nonneg _) D0
  have k1 := mul_le_mul_of_nonneg_right hu1 R0
  have k2 := mul_le_mul_of_nonneg_right hu1 qd0
  have k3 := mul_le_mul_of_nonneg_right hu1 (abs_nonneg (o * d))
  have k4 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg (abs_nonneg m) D0)
  have k5 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg (abs_nonneg (m + κ)) D0)
  have k6 := mul_le_mul_of_nonneg_right hηu D0
  have hR' : |Q| * |d| ≤ 1024 / 1023 * |r| := by linarith
  have hq' : |q| * |d| ≤ 1024 / 1021 * (|Q| * |d| + u * |d|) := by linarith
  have hO' : |o * d| ≤ 1024 / 1023 * (|s| + η) := by linarith
  have hM' : |m + κ| * |d| ≤ 101 / 100 * (|s| + η) := by linarith [abs_nonneg s]
  -- and the ones that the size `Z` multiplies
  have hRZ := mul_le_mul_of_nonneg_right hR' Z0
  have hqZ : |q| * |d| * Z ≤ 101 / 100 * (|r| * Z) + 2 * (u * |d|) := by
    have a := mul_le_mul_of_nonneg_right hq Z0
    have b := mul_le_mul_of_nonneg_right hZ D0
    have c := mul_le_mul_of_nonneg_right hu1 (mul_nonneg qd0 Z0)
    have e := mul_nonneg (abs_nonneg r) Z0
    have g := mul_nonneg hu D0
    linarith
  have f1 := mul_le_mul_of_nonneg_left hRZ hu
  have f2 := mul_le_mul_of_nonneg_left hqZ hu
  have f3 := mul_le_mul_of_nonneg_left hO' hu
  have f4 := mul_le_mul_of_nonneg_left hM' hu
  have rZ := mul_nonneg hu (mul_nonneg (abs_nonneg r) Z0)
  have us := mul_nonneg hu (abs_nonneg s)
  have ud := mul_nonneg hu D0
  have uη := mul_le_mul_of_nonneg_right hu1 hη
  have uud := mul_le_mul_of_nonneg_right hu1 ud
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardSubstitution_holds {u η a h c d Z q₀ m₀ o₀ r₀ s₀ g q₁ m₁ o₁ r₁ s₁ : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1024) (hη : 0 ≤ η) (hηu : η ≤ u) (hcZ : |c| ≤ Z) (hZ : η * Z ≤ u)
    (hq₀ : |q₀ - a / h| ≤ u * |a / h| + η) (hm₀ : |m₀ - q₀ * c| ≤ u * |q₀ * c| + η)
    (ho₀ : |o₀ - (1 + m₀)| ≤ u * |1 + m₀|) (hs₀ : |s₀ - -(o₀ * d)| ≤ u * |o₀ * d| + η)
    (hr₀ : |r₀ - -(q₀ * d)| ≤ u * |q₀ * d|) (hg : |g - (1 - a)| ≤ u * |1 - a|)
    (hq₁ : |q₁ - g / h| ≤ u * |g / h| + η) (hm₁ : |m₁ - q₁ * c| ≤ u * |q₁ * c| + η)
    (ho₁ : |o₁ - (m₁ - 1)| ≤ u * |m₁ - 1|) (hs₁ : |s₁ - o₁ * d| ≤ u * |o₁ * d| + η)
    (hr₁ : |r₁ - q₁ * d| ≤ u * |q₁ * d|) : -- --- CONCL ---
    |r₀ - -(a / h) * d| * Z + |s₀ - -(1 + a / h * c) * d|
        ≤ 16 * u * (|s₀| + |r₀| * Z + |d|) + 8 * η ∧
      |r₁ - (1 - a) / h * d| * Z + |s₁ - ((1 - a) / h * c - 1) * d|
        ≤ 16 * u * (|s₁| + |r₁| * Z + |d|) + 8 * η := by -- --- PROOF ---
  have flip : ∀ x y : ℝ, |-x - y| = |x - -y| := fun x y => by rw [← abs_neg]; congr 1; ring
  constructor
  · -- the inactive side, with the signs turned
    have key := aux_side (q := a / h) (Q := q₀) (r := -r₀) (s := -s₀) (m := m₀) (o := o₀) (d := d)
      (κ := 1) hu hu1 hη hηu hcZ hZ
      (hq₀.trans (by linarith [mul_nonneg hu (abs_nonneg (a / h))]))
      (by rwa [flip]) hm₀ (by rwa [add_comm m₀]) (by rwa [flip])
    rwa [flip, flip, abs_neg, abs_neg, show -(a / h * d) = -(a / h) * d by ring,
      show -((a / h * c + 1) * d) = -(1 + a / h * c) * d by ring] at key
  · -- the active side: the quotient has the difference's rounding too
    have hQ : |q₁ - (1 - a) / h| ≤ 3 * u * |(1 - a) / h| + η := by
      have e : |g / h - (1 - a) / h| ≤ u * |(1 - a) / h| := by
        rw [← sub_div, abs_div, abs_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hg (abs_nonneg _)
      have G : |g / h| ≤ (1 + u) * |(1 - a) / h| := by
        linarith [abs_sub_abs_le_abs_sub (g / h) ((1 - a) / h)]
      have k := mul_le_mul_of_nonneg_left G hu
      have k' := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu (abs_nonneg ((1 - a) / h)))
      linarith [abs_sub_le q₁ (g / h) ((1 - a) / h), mul_nonneg hu (abs_nonneg ((1 - a) / h))]
    have key := aux_side (κ := -1) hu hu1 hη hηu hcZ hZ hQ hr₁ hm₁
      (by rwa [← sub_eq_add_neg]) hs₁
    rwa [← sub_eq_add_neg] at key

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
