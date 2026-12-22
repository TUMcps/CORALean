module

public import CORALean.NN.Layers.Definitions.Basic
public import CORALean.NN.Layers.Definitions.Conv2d
public import CORALean.NN.Layers.Operations.Conv2d
public import CORALean.NN.Layers.Theorems.Basic
public import CORALean.NN.Layers.Theorems.LinearEncloses

@[expose] public section

/-!
# What `Layer.conv2d` encloses

The convolution the stored kernel denotes over ℝ (`Conv2dGeometry.conv`): the zero-padded input,
read at the strided and dilated positions of its group's channels, weighted and summed, plus the
bias. It is the linear layer's soundness at the stencil: the taps of one output that are not on the
padding read distinct inputs, so each matrix entry holds exactly one weight.

## Inputs
* `g` – geometry of the convolution
* `K` – kernel, a row per output channel
* `b` – bias of every output neuron

## Hypotheses
* `hg` – the geometry is valid

## Conclusion
* the layer encloses the convolution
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

/-- A first-match row against a vector is the sum over the taps that read an entry, if no two read
the same one. -/
private theorem aux_dot (x : Vec ℝ n) : -- --- CONCL ---
    ∀ {k : ℕ} (t : Fin k → Option ℕ) (v : Fin k → 𝕋),
      (∀ a b i, t a = some i → t b = some i → a = b) →
      ∑ i : Fin n, toReal (Fin.foldr k (fun l acc => if t l = some i.1 then v l else acc)
          FloatOps.zero) * x i
        = ∑ l, (t l).elim 0 fun i =>
            toReal (v l) * if h : i < n then x ⟨i, h⟩ else 0 := by -- --- PROOF ---
  intro k
  induction k with
  | zero => intro t v _; simp [Fin.foldr_zero, toReal_zero]
  | succ k ih =>
    intro t v ht
    have hrec := ih (fun l => t l.succ) (fun l => v l.succ)
      fun a b i ha hb => Fin.succ_injective _ (ht _ _ i ha hb)
    rw [Fin.sum_univ_succ, ← hrec]
    simp only [Fin.foldr_succ]
    -- the input the first tap reads, if any, gets its weight and none of the later ones
    cases h0 : t 0 with
    | none => simp
    | some i0 =>
      -- no later tap reads it
      have hz : ∀ i : ℕ, i = i0 →
          Fin.foldr k (fun l acc => if t l.succ = some i then v l.succ else acc) FloatOps.zero
            = FloatOps.zero := by
        intro i hi
        have : ∀ l : Fin k, t l.succ ≠ some i := fun l hl =>
          Fin.succ_ne_zero l (ht _ _ i hl (hi ▸ h0))
        -- a fold that admits no tap stays at its start
        have key : ∀ (m : ℕ) (p : Fin m → Prop) [DecidablePred p] (u : Fin m → 𝕋),
            (∀ l, ¬ p l) → Fin.foldr m (fun l acc => if p l then u l else acc) FloatOps.zero
              = FloatOps.zero := by
          intro m
          induction m with
          | zero => intros; simp
          | succ m ihm =>
            intro p _ u hp
            rw [Fin.foldr_succ, if_neg (hp 0)]
            exact ihm (fun l => p l.succ) (fun l => u l.succ) fun l => hp l.succ
        exact key k _ _ this
      -- the row splits into the first tap's entry and the rest
      have split : ∀ i : Fin n,
          toReal (if some i0 = some i.1 then v 0 else
              Fin.foldr k (fun l acc => if t l.succ = some i.1 then v l.succ else acc)
                FloatOps.zero) * x i
            = (if i.1 = i0 then toReal (v 0) * x i else 0)
              + toReal (Fin.foldr k (fun l acc => if t l.succ = some i.1 then v l.succ else acc)
                  FloatOps.zero) * x i := by
        intro i
        by_cases hi : i.1 = i0
        · rw [if_pos (by rw [hi]), if_pos hi, hz _ hi, toReal_zero]
          ring
        · rw [if_neg (by simpa [eq_comm] using hi), if_neg hi, zero_add]
      -- the first tap's part is one term of the sum, or none where it reads beyond the vector
      rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib]
      congr 1
      show _ = toReal (v 0) * _
      split
      · rename_i hlt
        rw [Finset.sum_eq_single (⟨i0, hlt⟩ : Fin n)]
        · simp
        · intro i _ hi
          rw [if_neg fun h => hi (Fin.ext h)]
        · simp
      · rename_i hlt
        rw [mul_zero]
        exact Finset.sum_eq_zero fun i _ => if_neg fun h : i.1 = i0 => hlt (h ▸ i.2)

/-- A row-major index of three with the last two in range determines all three. -/
private theorem aux_flat_inj {H Wd c c' h h' w w' : ℕ} (hh : h < H) (hh' : h' < H) (hw : w < Wd)
    (hw' : w' < Wd) (e : (c * H + h) * Wd + w = (c' * H + h') * Wd + w') : -- --- CONCL ---
    c = c' ∧ h = h' ∧ w = w' := by -- --- PROOF ---
  have split : ∀ {b a a' r r' : ℕ}, r < b → r' < b → a * b + r = a' * b + r' →
      a = a' ∧ r = r' := by
    intro b a a' r r' hr hr' e
    have hb : 0 < b := by omega
    have h1 := congrArg (· / b) e
    have h2 := congrArg (· % b) e
    simp only [Nat.mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨e1, hw⟩ := split hw hw' e
  obtain ⟨hc, hh⟩ := split hh hh' e1
  exact ⟨hc, hh, hw⟩

/-- The tap `(ci, ky, kx)` of the flat kernel index, read back. -/
private theorem aux_tapIndex (g : Conv2dGeometry) {ci ky kx : ℕ} (hy : ky < g.kh)
    (hx : kx < g.kw) : -- --- CONCL ---
    ((ci * g.kh + ky) * g.kw + kx) / (g.kh * g.kw) = ci ∧
      ((ci * g.kh + ky) * g.kw + kx) / g.kw % g.kh = ky ∧
      ((ci * g.kh + ky) * g.kw + kx) % g.kw = kx := by -- --- PROOF ---
  have hw : 0 < g.kw := by omega
  have hh : 0 < g.kh := by omega
  have h1 : ((ci * g.kh + ky) * g.kw + kx) / g.kw = ci * g.kh + ky := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hx, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm g.kh, ← Nat.div_div_eq_div_mul, h1, Nat.mul_comm, Nat.mul_add_div hh,
      Nat.div_eq_of_lt hy, Nat.add_zero]
  · rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

/-- A sum over the flat kernel is the triple sum over its channel, row and column. -/
private theorem aux_sum_taps (a b c : ℕ) (f : ℕ → ℝ) : -- --- CONCL ---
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


-- =======================================  MAIN THEOREM  ======================================= --

/-- The layer encloses the convolution of the stored kernel: `x` is read as the `C x H x Wd` image
row-major (`n` is `g.inDim` where CORA.cpp calls it), output `j` is entry
`(j / (Ho Wo), j / Wo % Ho, j % Wo)`. -/
theorem Layer.conv2d_encloses (g : Conv2dGeometry) (hg : g.IsValid)
    (K : Fin g.outC → Fin g.taps → 𝕋) (b : Vec 𝕋 g.outDim) : -- --- CONCL ---
    (Layer.conv2d (S := S) g K b).Encloses fun (x : Vec ℝ n) j =>
      g.conv (fun o ci ky kx => if h : o < g.outC ∧ (ci * g.kh + ky) * g.kw + kx < g.taps
          then toReal (K ⟨o, h.1⟩ ⟨_, h.2⟩) else 0)
        (fun c h w => if hi : (c * g.H + h) * g.Wd + w < n then x ⟨_, hi⟩ else 0)
        (j.1 / (g.Ho * g.Wo)) (j.1 / g.Wo % g.Ho) (j.1 % g.Wo) + toReal (b j) := by -- --- PROOF ---
  refine (Layer.linear_encloses _ b).congr fun x => funext fun j => ?_
  symm
  show (toRealMat (Layer.step_conv2dMat g K) *ᵥ x) j + toReal (b j) = _
  congr 1
  -- the output channel is in range
  have ho : j.1 / (g.Ho * g.Wo) < g.outC := by
    refine Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.2 ?_)
    show g.outC * g.Ho * g.Wo = g.Ho * g.Wo * g.outC
    ring
  set o := j.1 / (g.Ho * g.Wo) with ho_def
  -- no two taps of one output read the same input
  have hinj : ∀ a b' : Fin g.taps, ∀ i, Layer.step_conv2dTap g j.1 a.1 = some i →
      Layer.step_conv2dTap g j.1 b'.1 = some i → a = b' := by
    intro a a' i ha ha'
    unfold Layer.step_conv2dTap at ha ha'
    dsimp only at ha ha'
    split_ifs at ha with h1
    split_ifs at ha' with h2
    rw [Option.some.injEq] at ha ha'
    obtain ⟨hc, hh, hw⟩ := aux_flat_inj (by omega) (by omega) (by omega) (by omega)
      (ha.trans ha'.symm)
    have hc' := Nat.add_left_cancel hc
    have hky : a.1 / g.kw % g.kh = a'.1 / g.kw % g.kh :=
      Nat.eq_of_mul_eq_mul_right hg.dh_pos (by omega)
    have hkx : a.1 % g.kw = a'.1 % g.kw := Nat.eq_of_mul_eq_mul_right hg.dw_pos (by omega)
    have back : ∀ l : ℕ, (l / (g.kh * g.kw) * g.kh + l / g.kw % g.kh) * g.kw + l % g.kw = l := by
      intro l
      rw [Nat.mul_comm g.kh, ← Nat.div_div_eq_div_mul, Nat.div_add_mod', Nat.div_add_mod']
    exact Fin.ext (by rw [← back a.1, ← back a'.1, hc', hky, hkx])
  -- the row against `x`, tap by tap
  have hrow := aux_dot (𝕋 := 𝕋) x (fun l : Fin g.taps => Layer.step_conv2dTap g j.1 l.1)
    (fun l => K ⟨o, ho⟩ l) hinj
  have hmat : (toRealMat (Layer.step_conv2dMat (n := n) g K) *ᵥ x) j
      = (∑ i : Fin n, toReal (Fin.foldr g.taps (fun l acc =>
          if Layer.step_conv2dTap g j.1 l.1 = some i.1 then K ⟨o, ho⟩ l else acc)
          (FloatOps.zero : 𝕋)) * x i : ℝ) := by
    show (∑ i : Fin n, toReal (Layer.step_conv2dMat g K j i) * x i : ℝ) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Layer.step_conv2dMat
    simp only [← ho_def, dif_pos ho]
  rw [hmat, hrow]
  -- the sum over the taps as a function of the flat index alone
  set F : ℕ → ℝ := fun l => (Layer.step_conv2dTap g j.1 l).elim 0 fun i =>
    (if h : l < g.taps then toReal (K ⟨o, ho⟩ ⟨l, h⟩) else 0) *
      if h : i < n then x ⟨i, h⟩ else 0 with hF
  have hsum : (∑ l : Fin g.taps, (Layer.step_conv2dTap g j.1 l.1).elim 0 fun i =>
      toReal (K ⟨o, ho⟩ l) * if h : i < n then x ⟨i, h⟩ else 0) = ∑ l : Fin g.taps, F l.1 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hF, l.2, dif_pos]
  -- the flat kernel index split into channel, row and column
  rw [hsum]
  refine (aux_sum_taps g.cg g.kh g.kw F).trans ?_
  unfold Conv2dGeometry.conv
  refine Finset.sum_congr rfl fun ci hci => Finset.sum_congr rfl fun ky hky =>
    Finset.sum_congr rfl fun kx hkx => ?_
  rw [Finset.mem_range] at hci hky hkx
  have hl : (ci * g.kh + ky) * g.kw + kx < g.taps := by
    have h1 : ci * g.kh + ky < g.cg * g.kh := by
      have := Nat.mul_le_mul_right g.kh (Nat.succ_le_of_lt hci)
      rw [Nat.succ_mul] at this
      omega
    have h2 := Nat.mul_le_mul_right g.kw (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at h2
    show _ < g.cg * g.kh * g.kw
    omega
  obtain ⟨e1, e2, e3⟩ := aux_tapIndex g (ci := ci) hky hkx
  -- the tap of `(ci, ky, kx)` reads the padded input at its position, or nothing
  simp only [hF, Layer.step_conv2dTap, e1, e2, e3, dif_pos hl, dif_pos (And.intro ho hl), ← ho_def,
    Conv2dGeometry.padded]
  split <;> simp

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
