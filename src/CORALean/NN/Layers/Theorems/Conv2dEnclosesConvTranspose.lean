module

public import CORALean.NN.Layers.Theorems.Conv2dEncloses

@[expose] public section

/-!
# `Layer.conv2d` at the flipped geometry is the transposed convolution

CORA.cpp runs a transposed convolution of stride and dilation one, without groups, as a convolution
from the small image to the large one, at the kernel with the channels swapped and turned by 180
degrees and at the pads `k - 1 - p`. That convolution is the adjoint of the forward one
(`Conv2dGeometry.convTranspose`), so the layer encloses the transposed convolution.

## Inputs
* `g` – geometry of the forward convolution
* `K` – kernel of the flipped convolution, a row per output channel
* `b` – bias of every output neuron

## Hypotheses
* `hg` – the forward geometry is valid
* `hf` – the flipped geometry is valid, the one the layer runs at
* `hs` – both strides are one
* `hd` – both dilations are one
* `hgr` – one group
* `hp` – every pad is at most the kernel size minus one

## Conclusion
* the layer encloses the transposed convolution by the kernel read back
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSet ContSetLike Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.OfInterval S 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A double sum over a grid with one admissible cell: its value, or zero. -/
private theorem aux_pick (M N p q kh kw : ℕ) (f : ℕ → ℕ → ℝ) : -- --- CONCL ---
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
        if i + kh = p ∧ j + kw = q then f i j else 0)
      = if kh ≤ p ∧ p - kh < M ∧ kw ≤ q ∧ q - kw < N then
          f (p - kh) (q - kw) else 0 := by -- --- PROOF ---
  split
  · rename_i h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [Finset.sum_eq_single (p - kh), Finset.sum_eq_single (q - kw)]
    · rw [if_pos (by omega)]
    · exact fun j _ hj => if_neg (by omega)
    · simp [h4]
    · exact fun i _ hi => Finset.sum_eq_zero fun j _ => if_neg (by omega)
    · simp [h2]
  · rename_i h
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => if_neg fun e => h ?_
    rw [Finset.mem_range] at hi hj
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The flipped geometry's convolution is the adjoint of the forward one. -/
private theorem aux_flip_conv (g : Conv2dGeometry) (hs : g.sh = 1 ∧ g.sw = 1) (hd : g.dh = 1 ∧
    g.dw = 1) (hgr : g.groups = 1) (hp : g.pt ≤ g.kh - 1 ∧ g.pl ≤ g.kw - 1)
    (K y : ℕ → _) {c h w : ℕ} (hc : c < g.C) : -- --- CONCL ---
    g.flip.conv K y c h w = g.convTranspose (g.unflip K) y c h w := by -- --- PROOF ---
  have hcg : g.cg = g.C := by simp [Conv2dGeometry.cg, hgr]
  have hf : g.flip.cg = g.outC := by simp [Conv2dGeometry.cg, Conv2dGeometry.flip]
  have hgroup : ∀ o ∈ Finset.range g.outC, o / (g.outC / 1) = 0 := fun o ho => by
    rw [Nat.div_one]
    exact Nat.div_eq_of_lt (Finset.mem_range.mp ho)
  have hcflip : c / (g.flip.outC / g.flip.groups) = 0 := by
    show c / (g.C / 1) = 0
    rw [Nat.div_one, Nat.div_eq_of_lt hc]
  unfold Conv2dGeometry.conv Conv2dGeometry.convTranspose
  rw [hf, hcflip]
  refine Finset.sum_congr rfl fun o ho => ?_
  -- the kernel turned: `ky` runs backwards
  show (∑ ky ∈ Finset.range g.kh, ∑ kx ∈ Finset.range g.kw,
      K c o ky kx * g.flip.padded y (0 * g.outC + o) (h * 1 + ky * 1) (w * 1 + kx * 1)) = _
  rw [← Finset.sum_range_reflect _ g.kh]
  refine Finset.sum_congr rfl fun ky hky => ?_
  rw [← Finset.sum_range_reflect _ g.kw]
  refine Finset.sum_congr rfl fun kx hkx => ?_
  rw [Finset.mem_range] at hky hkx
  -- the one input channel that is `c`
  have hci : ∀ i j : ℕ, (∑ ci ∈ Finset.range g.cg,
      if o / (g.outC / g.groups) * g.cg + ci = c ∧ i * g.sh + ky * g.dh = h + g.pt ∧
          j * g.sw + kx * g.dw = w + g.pl
        then g.unflip K o ci ky kx * y o i j else 0)
      = if i + ky = h + g.pt ∧ j + kx = w + g.pl then g.unflip K o c ky kx * y o i j else 0 := by
    intro i j
    simp only [hcg, hgr, hgroup o ho, hs.1, hs.2, hd.1, hd.2, Nat.mul_one, Nat.zero_mul,
      Nat.zero_add]
    rw [Finset.sum_eq_single c]
    · simp only [true_and]
    · exact fun ci _ hci => if_neg fun e => hci e.1
    · exact fun hn => absurd (Finset.mem_range.mpr hc) hn
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hci i j, aux_pick]
  simp only [Conv2dGeometry.unflip, Conv2dGeometry.padded, Conv2dGeometry.flip, Nat.zero_mul,
    Nat.zero_add, Nat.mul_one, mul_ite, mul_zero]
  refine if_congr (by omega) ?_ rfl
  congr 2 <;> omega


-- =======================================  MAIN THEOREM  ======================================= --

/-- The layer at `g.flip` encloses the transposed convolution of `g`: the set's vectors are `g`'s
output images, the layer's outputs `g`'s input images, `(c, h, w)` row-major. -/
theorem Layer.conv2d_encloses_convTranspose (g : Conv2dGeometry) (hg : g.IsValid)
    (hf : g.flip.IsValid) (hs : g.sh = 1 ∧ g.sw = 1) (hd : g.dh = 1 ∧ g.dw = 1) (hgr : g.groups = 1)
    (hp : g.pt ≤ g.kh - 1 ∧ g.pl ≤ g.kw - 1 ∧ g.pb ≤ g.kh - 1 ∧ g.pr ≤ g.kw - 1)
    (K : Fin g.flip.outC → Fin g.flip.taps → 𝕋) (b : Vec 𝕋 g.flip.outDim) : -- --- CONCL ---
    (Layer.conv2d (S := S) g.flip K b).Encloses fun (y : Vec ℝ n) j =>
      g.convTranspose (g.unflip fun c o ky kx =>
          if h : c < g.flip.outC ∧ (o * g.kh + ky) * g.kw + kx < g.flip.taps
          then toReal (K ⟨c, h.1⟩ ⟨_, h.2⟩) else 0)
        (fun o i k => if hi : (o * g.Ho + i) * g.Wo + k < n then y ⟨_, hi⟩ else 0)
        (j.1 / (g.H * g.Wd)) (j.1 / g.Wd % g.H) (j.1 % g.Wd) + toReal (b j) := by -- --- PROOF ---
  -- the flipped geometry's output is `g`'s input
  have hfit_h := hg.fit_h
  have hfit_w := hg.fit_w
  rw [hd.1, Nat.one_mul] at hfit_h
  rw [hd.2, Nat.one_mul] at hfit_w
  have hkh := hg.kh_pos
  have hkw := hg.kw_pos
  have hHo : g.Ho = g.H + g.pt + g.pb - g.kh + 1 := by
    unfold Conv2dGeometry.Ho
    rw [hd.1, hs.1, Nat.div_one, Nat.one_mul]
    omega
  have hWo : g.Wo = g.Wd + g.pl + g.pr - g.kw + 1 := by
    unfold Conv2dGeometry.Wo
    rw [hd.2, hs.2, Nat.div_one, Nat.one_mul]
    omega
  have hff_h : 1 * (g.kh - 1) + 1 ≤ g.Ho + (g.kh - 1 - g.pt) + (g.kh - 1 - g.pb) := hf.fit_h
  have hff_w : 1 * (g.kw - 1) + 1 ≤ g.Wo + (g.kw - 1 - g.pl) + (g.kw - 1 - g.pr) := hf.fit_w
  -- its height and width, from the fit of both kernels
  have hH : g.flip.Ho = g.H := by
    show (g.Ho + (g.kh - 1 - g.pt) + (g.kh - 1 - g.pb) - (1 * (g.kh - 1) + 1)) / 1 + 1 = g.H
    rw [Nat.div_one]
    omega
  have hW : g.flip.Wo = g.Wd := by
    show (g.Wo + (g.kw - 1 - g.pl) + (g.kw - 1 - g.pr) - (1 * (g.kw - 1) + 1)) / 1 + 1 = g.Wd
    rw [Nat.div_one]
    omega
  refine (Layer.conv2d_encloses g.flip hf K b).congr fun y => funext fun j => ?_
  -- the output channel is one of `g`'s input channels
  have hj : j.1 / (g.H * g.Wd) < g.C := by
    refine Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.2 ?_)
    show g.C * g.flip.Ho * g.flip.Wo = g.H * g.Wd * g.C
    rw [hH, hW]
    ring
  -- the flipped convolution there is the adjoint
  rw [hH, hW]
  exact (congrArg (· + toReal (b j)) (aux_flip_conv g hs hd hgr ⟨hp.1, hp.2.1⟩ _ _ hj)).symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
