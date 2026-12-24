module

public import CORALean.NN.Layers.Operations.Conv2dTranspose
public import CORALean.NN.Layers.Theorems.Conv2dGeometryMatMulVec
public import CORALean.NN.Layers.Theorems.LinearEncloses

@[expose] public section

/-!
# What `Layer.conv2dTranspose` encloses

The transposed convolution the stored kernel denotes over ℝ (`Conv2dGeometry.convTranspose`), plus
the bias, at any stride, dilation, pads and groups. Column `j` of the stencil matrix is the
convolution of the image that is one at `j` and zero elsewhere (`Conv2dGeometry.mat_mulVec`), so the
transposed matrix adds every entry of the small image to each place its window covers.

## Inputs
* `g` – geometry of the convolution from the output back to the input
* `K` – kernel, a row per input channel of the layer
* `b` – bias of every output neuron

## Hypotheses
* `hg` – the geometry is valid

## Conclusion
* the layer encloses the transposed convolution
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSet ContSetLike Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.OfInterval S 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sum over a row-major index of three is the triple sum. -/
private theorem aux_sum_flat (a b c : ℕ) (f : ℕ → ℝ) : -- --- CONCL ---
    ∑ l : Fin (a * b * c), f l
      = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range c,
          f ((i * b + j) * c + k) := by -- --- PROOF ---
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  simp only [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => congrArg f ?_
  simp only [finProdFinEquiv_apply_val]
  ring

/-- The last two of four sums moved to the front. -/
private theorem aux_sum_swap (A B C D : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ A, ∑ k ∈ B, ∑ y ∈ C, ∑ x ∈ D, f i k y x
      = ∑ y ∈ C, ∑ x ∈ D, ∑ i ∈ A, ∑ k ∈ B, f i k y x := by
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]

/-- The parts of a row-major index of three. -/
private theorem aux_parts {b c i j k : ℕ} (hj : j < b) (hk : k < c) : -- --- CONCL ---
    ((i * b + j) * c + k) / (b * c) = i ∧ ((i * b + j) * c + k) / c % b = j ∧
      ((i * b + j) * c + k) % c = k := by -- --- PROOF ---
  have hc : 0 < c := by omega
  have hb : 0 < b := by omega
  have h1 : ((i * b + j) * c + k) / c = i * b + j := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hk, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm b, ← Nat.div_div_eq_div_mul, h1, Nat.mul_comm, Nat.mul_add_div hb,
      Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

/-- The padded image that is one at the entry `j` and zero elsewhere: one at that entry's place. -/
private theorem aux_padded_single (g : Conv2dGeometry) (j : Fin g.inDim)
    (c py px : ℕ) : -- --- CONCL ---
    g.padded (fun c h w => if hi : (c * g.H + h) * g.Wd + w < g.inDim
        then (Pi.single j 1 : Vec ℝ g.inDim) ⟨_, hi⟩ else 0) c py px
      = if c = j.1 / (g.H * g.Wd) ∧ py = j.1 / g.Wd % g.H + g.pt ∧ px = j.1 % g.Wd + g.pl
        then 1 else 0 := by -- --- PROOF ---
  have hpos : 0 < g.H * g.Wd := by
    rcases Nat.eq_zero_or_pos (g.H * g.Wd) with h | h
    · have : g.inDim = 0 := by unfold Conv2dGeometry.inDim; rw [Nat.mul_assoc, h, Nat.mul_zero]
      exact absurd j.2 (by omega)
    · exact h
  have hH : 0 < g.H := Nat.pos_of_mul_pos_right hpos
  have hW : 0 < g.Wd := Nat.pos_of_mul_pos_left hpos
  have hh := Nat.mod_lt (j.1 / g.Wd) hH
  have hw := Nat.mod_lt j.1 hW
  have back : (j.1 / (g.H * g.Wd) * g.H + j.1 / g.Wd % g.H) * g.Wd + j.1 % g.Wd = j.1 := by
    rw [Nat.mul_comm g.H, ← Nat.div_div_eq_div_mul, Nat.div_add_mod', Nat.div_add_mod']
  unfold Conv2dGeometry.padded
  by_cases hin : g.pt ≤ py ∧ py < g.pt + g.H ∧ g.pl ≤ px ∧ px < g.pl + g.Wd
  · rw [if_pos hin]
    beta_reduce
    by_cases he : c = j.1 / (g.H * g.Wd) ∧ py = j.1 / g.Wd % g.H + g.pt ∧ px = j.1 % g.Wd + g.pl
    · -- the entry itself
      have hidx : (c * g.H + (py - g.pt)) * g.Wd + (px - g.pl) = j.1 := by
        rw [he.2.1, he.2.2, Nat.add_sub_cancel, Nat.add_sub_cancel, he.1, back]
      rw [if_pos he, dif_pos (hidx ▸ j.2)]
      rw [show (⟨_, hidx ▸ j.2⟩ : Fin g.inDim) = j from Fin.ext hidx, Pi.single_eq_same]
    · -- another entry
      rw [if_neg he]
      split
      · rename_i hi
        rw [Pi.single_eq_of_ne]
        intro hj
        have hidx : (c * g.H + (py - g.pt)) * g.Wd + (px - g.pl) = j.1 := congrArg Fin.val hj
        obtain ⟨p1, p2, p3⟩ := aux_parts (i := c) (show py - g.pt < g.H by omega)
          (show px - g.pl < g.Wd by omega)
        rw [hidx] at p1 p2 p3
        exact he ⟨p1.symm, by omega, by omega⟩
      · rfl
  · rw [if_neg hin, if_neg fun he => hin (by omega)]


-- =======================================  MAIN THEOREM  ======================================= --

/-- The layer encloses the transposed convolution of the stored kernel: the set's vectors are the
images `(outC, Ho, Wo)` of `g`, the layer's outputs the images `(C, H, Wd)`, both row-major. -/
theorem Layer.conv2dTranspose_encloses (g : Conv2dGeometry) (hg : g.IsValid)
    (K : Fin g.outC → Fin g.taps → 𝕋) (b : Vec 𝕋 g.inDim) : -- --- CONCL ---
    (Layer.conv2dTranspose (S := S) g K b).Encloses fun (y : Vec ℝ g.outDim) j =>
      g.convTranspose (fun o ci ky kx => if h : o < g.outC ∧ (ci * g.kh + ky) * g.kw + kx < g.taps
          then toReal (K ⟨o, h.1⟩ ⟨_, h.2⟩) else 0)
        (fun o i k => if hi : (o * g.Ho + i) * g.Wo + k < g.outDim then y ⟨_, hi⟩ else 0)
        (j.1 / (g.H * g.Wd)) (j.1 / g.Wd % g.H) (j.1 % g.Wd) + toReal (b j) := by -- --- PROOF ---
  refine (Layer.linear_encloses _ b).congr fun y => funext fun j => ?_
  symm
  show (∑ i : Fin g.outDim, toReal (g.mat (n := g.inDim) K i j) * y i) + toReal (b j) = _
  congr 1
  set Kr : ℕ → ℕ → ℕ → ℕ → ℝ := fun o ci ky kx =>
    if h : o < g.outC ∧ (ci * g.kh + ky) * g.kw + kx < g.taps
      then toReal (K ⟨o, h.1⟩ ⟨_, h.2⟩) else 0 with hKr
  -- column `j` of the stencil matrix, by the convolution of the unit image
  have hcol : ∀ i : Fin g.outDim, toReal (g.mat (n := g.inDim) K i j)
      = ∑ ci ∈ Finset.range g.cg, ∑ ky ∈ Finset.range g.kh, ∑ kx ∈ Finset.range g.kw,
          Kr (i.1 / (g.Ho * g.Wo)) ci ky kx *
            if i.1 / (g.Ho * g.Wo) / (g.outC / g.groups) * g.cg + ci = j.1 / (g.H * g.Wd) ∧
                i.1 / g.Wo % g.Ho * g.sh + ky * g.dh = j.1 / g.Wd % g.H + g.pt ∧
                i.1 % g.Wo * g.sw + kx * g.dw = j.1 % g.Wd + g.pl then 1 else 0 := fun i => by
    have h := Conv2dGeometry.mat_mulVec g hg K (Pi.single j 1 : Vec ℝ g.inDim) i
    rw [Matrix.mulVec_single_one] at h
    refine Eq.trans h ?_
    unfold Conv2dGeometry.conv
    simp only [aux_padded_single, hKr]
  simp only [hcol]
  -- the sum over the small image, by channel, row and column
  set F : ℕ → ℝ := fun i => (∑ ci ∈ Finset.range g.cg, ∑ ky ∈ Finset.range g.kh,
      ∑ kx ∈ Finset.range g.kw, Kr (i / (g.Ho * g.Wo)) ci ky kx *
        if i / (g.Ho * g.Wo) / (g.outC / g.groups) * g.cg + ci = j.1 / (g.H * g.Wd) ∧
            i / g.Wo % g.Ho * g.sh + ky * g.dh = j.1 / g.Wd % g.H + g.pt ∧
            i % g.Wo * g.sw + kx * g.dw = j.1 % g.Wd + g.pl then 1 else 0) *
      (if hi : i < g.outDim then y ⟨i, hi⟩ else 0) with hF
  refine (Finset.sum_congr rfl fun i _ => by simp only [hF, i.2, dif_pos] :
    _ = ∑ i : Fin g.outDim, F i.1).trans ?_
  refine (aux_sum_flat g.outC g.Ho g.Wo F).trans ?_
  unfold Conv2dGeometry.convTranspose
  refine Finset.sum_congr rfl fun o _ => ?_
  -- the same terms, the kernel's sums moved outside
  have hterm : ∀ i ∈ Finset.range g.Ho, ∀ k ∈ Finset.range g.Wo,
      F ((o * g.Ho + i) * g.Wo + k) = ∑ ky ∈ Finset.range g.kh, ∑ kx ∈ Finset.range g.kw,
        ∑ ci ∈ Finset.range g.cg,
          if o / (g.outC / g.groups) * g.cg + ci = j.1 / (g.H * g.Wd) ∧
              i * g.sh + ky * g.dh = j.1 / g.Wd % g.H + g.pt ∧
              k * g.sw + kx * g.dw = j.1 % g.Wd + g.pl
            then Kr o ci ky kx *
              (if hi : (o * g.Ho + i) * g.Wo + k < g.outDim then y ⟨_, hi⟩ else 0)
            else 0 := fun i hi k hk => by
    obtain ⟨e1, e2, e3⟩ := aux_parts (i := o) (Finset.mem_range.mp hi) (Finset.mem_range.mp hk)
    simp only [hF, e1, e2, e3, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ky _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kx _ => Finset.sum_congr rfl fun ci _ => ?_
    split <;> simp
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => hterm i hi k hk]
  exact aux_sum_swap _ _ _ _ _

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
