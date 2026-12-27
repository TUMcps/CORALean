module

public import CORALean.ContDynamics.LinearSysDT.Operations.ObserveStripBasedCoraFloat
public import CORALean.ContDynamics.LinearSysDT.Theorems.ErrMatFloatMem
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MinusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Interval.Float.Theorems.OriginExact
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.QuotientOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MemPointIn
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceGirardOuter
public import CORALean.ContSet.Zonotope.Real.Theorems.AbsCoefficientLeOne
public import CORALean.ContSet.Zonotope.Real.Theorems.MulCoefficient

@[expose] public section

/-!
# CORA.cpp's strip-based observers hold the state

A state of `Z` that meets the strips `|C x - m| ≤ σ`, `m` in the box of the measurement, is in the
cut zonotope at every gain `Λ`: `x = (I - Λ C) x + Λ (m + diag(σ) γ)` with `|γ| ≤ 1`, whose center,
generators and error part lie between the stored ends [1, Prop. 6]. VolMin-B's candidate along
`g_j` is the gain `g_j / (c g_j)`, the coefficient of `g_j` being what the strip leaves. With `y(k)`
in `C x(k) + V` the strips around `y(k) - c_V` hold `C x(k)`, so at any gains and choices every
estimate holds the state, by induction over the steps. The boxes of the data are those of
`LinearSysDT.observeDataCoraFloat_mem`.

## Inputs
* `A` – the state matrix
* `C` – the output matrix
* `cut` – the cut of the steps
* `X₀` – the initial zonotope
* `W` – the disturbance zonotope
* `V` – the noise zonotope
* `ρ` – the order of the estimates
* `y` – boxes of the measurements
* `d` – boxes of the known parts of the steps
* `x` – the true states
* `w` – the true disturbances
* `v` – the true noises
* `k` – step
* `R` – the estimate `k`

## Hypotheses
* `h0` – the start lies in `X₀`
* `hw` – the disturbances lie in `W`
* `hv` – the noises lie in `V`
* `hstep` – the known part of a step lies in its box
* `hy` – the measurement of a step lies in its box
* `hR` – `R` is the estimate `k`

## Conclusion
* the state at step `k` lies in the estimate `k`

## References

* [1] [V. T. H. Le, C. Stoica, T. Alamo, E. F. Camacho and D. Dumur. "Zonotopic guaranteed state
      estimation for uncertain systems". Automatica,
      2013.](../../../../../references/2013/le-automatica-zonotopic-estimation.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p q : ℕ}

namespace LinearSysDT


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A product of a member of an interval matrix and a member of a box. -/
private theorem aux_mem_mul {a b : ℕ} {IM : Interval (Mat 𝕋 a b)} {J : Interval (Vec 𝕋 b)}
    {M : Mat ℝ a b} {u : Vec ℝ b} (hM : M ∈ IM.toSet) (hu : u ∈ J.toSet) :
    M *ᵥ u ∈ (Interval.mtimesIntervalMat IM J).toSet :=
  Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr ⟨M, hM, _, hu, rfl⟩)

/-- A point of a zonotope by its coefficients and its error. -/
private theorem aux_exists_coefficients {Z : Zonotope (Vec 𝕋 n)} {x : Vec ℝ n}
    (hx : x ∈ Z.toSet) : ∃ (β : Fin Z.h → ℝ) (e : Vec ℝ n), (∀ l, |β l| ≤ 1) ∧
      e ∈ Z.I_error.toSet ∧ x = (toRealVec Z.c + ∑ l, β l • toRealVec (Z.G l)) + e := by
  obtain ⟨_, ⟨β, hβ, rfl⟩, e, he, rfl⟩ := hx
  exact ⟨β, e, hβ, he, rfl⟩

/-- The state that meets the strips is in the zonotope cut at the gain `Λ`. -/
private theorem aux_intersectStrip (C : Mat 𝕋 q n) (σ : Vec 𝕋 q) (Y : Interval (Vec 𝕋 q))
    (Λ : Mat 𝕋 n q) (Z : Zonotope (Vec 𝕋 n)) {x : Vec ℝ n} {m : Vec ℝ q} (hx : x ∈ Z.toSet)
    (hm : m ∈ Y.toSet) (hs : ∀ i, |(toRealMat C *ᵥ x) i - m i| ≤ toReal (σ i)) : -- --- CONCL ---
    x ∈ (step_intersectStripCoraFloat C σ Y Λ Z).toSet := by -- --- PROOF ---
  obtain ⟨β, e, hβ, he, hxdef⟩ := aux_exists_coefficients hx
  -- the matrix `I - Λ C` lies in the stored one
  set M : Mat ℝ n n := 1 - toRealMat Λ * toRealMat C with hMdef
  have hM : M ∈ (LinearSysDT.errMatFloat (fun a b => if a = b then (one : 𝕋) else zero) Λ
      C).materialiseMat.toSet := by
    rw [Interval.materialiseMat_eq]
    have h := LinearSysDT.errMatFloat_mem (fun a b => if a = b then (one : 𝕋) else zero) Λ C
    have hI : toRealMat (fun a b : Fin n => if a = b then (one : 𝕋) else zero) = 1 := by
      ext a b
      by_cases hab : a = b <;> simp [toRealMat, hab, Matrix.one_apply, toReal_one, toReal_zero]
    rwa [hI] at h
  -- the coefficients of the strips
  set γ : Fin q → ℝ := fun i =>
    Real.Zonotope.coefficient (toReal (σ i)) ((toRealMat C *ᵥ x) i - m i) with hγdef
  set τ : Fin q → Vec ℝ q := fun l => toRealVec fun i => if i = l then σ l else (zero : 𝕋) with hτ
  have hCx : toRealMat C *ᵥ x = m + ∑ l, γ l • τ l := by
    funext i
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single i]
    · have : γ i * toReal (σ i) = (toRealMat C *ᵥ x) i - m i := by
        rw [mul_comm]
        exact Real.Zonotope.mul_coefficient (hs i)
      simp only [Pi.smul_apply, smul_eq_mul, hτ, toRealVec, if_true]
      linarith
    · intro l _ hl
      simp [hτ, toRealVec, Ne.symm hl, toReal_zero]
    · simp
  refine Zonotope.ofEntryBounds_outer
    ⟨Z.h + q, toRealVec Z.c + toRealMat Λ *ᵥ (m - toRealMat C *ᵥ toRealVec Z.c),
      Fin.append (fun l => M *ᵥ toRealVec (Z.G l)) fun l => toRealMat Λ *ᵥ τ l⟩ _ ?_ ?_
    ⟨_, ⟨Fin.append β γ, ?_, rfl⟩, _, aux_mem_mul hM he, ?_⟩
  · -- the center
    refine Interval.plus_outer _ _ (Set.add_mem_add (Interval.mem_point Z.c)
      (aux_mem_mul (Interval.mem_point Λ) ?_))
    rw [Interval.materialise_eq]
    exact Interval.minus_outer _ _ (Set.sub_mem_sub hm
      (aux_mem_mul (Interval.mem_point C) (Interval.mem_point Z.c)))
  · -- the generators of `Z`, then those of the strips
    intro i
    refine Fin.addCases (fun l => ?_) fun l => ?_
    · simp only [Fin.append_left]
      exact aux_mem_mul hM (Interval.mem_point (Z.G l)) i
    · simp only [Fin.append_right]
      exact aux_mem_mul (Interval.mem_point Λ)
        (Interval.mem_point fun i => if i = l then σ l else zero) i
  · refine Fin.addCases (fun l => ?_) fun l => ?_
    · simpa using hβ l
    · simp only [Fin.append_right]
      exact Real.Zonotope.abs_coefficient_le_one (le_trans (abs_nonneg _) (hs l)) (hs l)
  · -- `x = (I - Λ C) x + Λ C x`
    have h1 : ∑ l, Fin.append β γ l • Fin.append (fun l => M *ᵥ toRealVec (Z.G l))
        (fun l => toRealMat Λ *ᵥ τ l) l =
        M *ᵥ (∑ l, β l • toRealVec (Z.G l)) + toRealMat Λ *ᵥ (∑ l, γ l • τ l) := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Matrix.mulVec_sum, Matrix.mulVec_smul]
    have h2 : ∑ l, γ l • τ l = toRealMat C *ᵥ x - m := by rw [hCx]; abel
    -- the generators split into those of `Z` and those of the strips
    show ((toRealVec Z.c + toRealMat Λ *ᵥ (m - toRealMat C *ᵥ toRealVec Z.c)) +
      ∑ l : Fin (Z.h + q), Fin.append β γ l • Fin.append (fun l => M *ᵥ toRealVec (Z.G l))
        (fun l => toRealMat Λ *ᵥ τ l) l) + M *ᵥ e = x
    have h3 : M *ᵥ x = M *ᵥ toRealVec Z.c + M *ᵥ (∑ l, β l • toRealVec (Z.G l)) + M *ᵥ e := by
      rw [hxdef, Matrix.mulVec_add, Matrix.mulVec_add]
    have h4 : ∀ v, M *ᵥ v = v - toRealMat Λ *ᵥ (toRealMat C *ᵥ v) := fun v => by
      rw [hMdef, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [h1, h2, Matrix.mulVec_sub, Matrix.mulVec_sub]
    rw [h4 x, h4 (toRealVec Z.c)] at h3
    rw [← sub_eq_zero] at h3 ⊢
    rw [← neg_eq_zero, ← h3]
    abel

/-- VolMin-B's candidate holds the state that meets its strip. -/
private theorem aux_bravo (c : Vec 𝕋 n) (s : 𝕋) (Y : Interval (Vec 𝕋 1)) (Z : Zonotope (Vec 𝕋 n))
    (j : Fin Z.h) {x : Vec ℝ n} {m : ℝ} (hx : x ∈ Z.toSet) (hm : (fun _ => m) ∈ Y.toSet)
    (hs : |toRealVec c ⬝ᵥ x - m| ≤ toReal s) : -- --- CONCL ---
    x ∈ (step_bravoCandidateCoraFloat c s Y Z j).toSet := by -- --- PROOF ---
  unfold step_bravoCandidateCoraFloat
  extract_lets C gj a over r t w ε center G
  split_ifs with hj
  swap
  · exact hx
  obtain ⟨β, e, hβ, he, hxdef⟩ := aux_exists_coefficients hx
  -- `c g_l` of every generator, that of `g_j` not `0`
  set α : Fin Z.h → ℝ := fun l => toRealVec c ⬝ᵥ toRealVec (Z.G l) with hα
  have ha : α ∈ a.toSet := by
    have h := aux_mem_mul (IM := Interval.point fun l => Z.G l)
      (Interval.mem_point (α := Mat 𝕋 Z.h n) fun l => Z.G l) (Interval.mem_point c)
    have hα' : α = toRealMat (fun l => Z.G l) *ᵥ toRealVec c := by
      funext l
      exact dotProduct_comm _ _
    simp only [a, Interval.materialise_eq]
    rw [hα']
    exact h
  have hαj : α j ≠ 0 := by
    have h := ha j
    rcases Bool.or_eq_true _ _ |>.mp hj with h' | h'
    · have := toReal_lt_of_ltStrict h'
      rw [toReal_zero] at this
      exact (this.trans_le h.1).ne'
    · have := toReal_lt_of_ltStrict h'
      rw [toReal_zero] at this
      exact (h.2.trans_lt this).ne
  -- the quotient by `c g_j` of a member of a box
  have hover : ∀ {q : ℕ} {J : Interval (Vec 𝕋 q)} {z : Vec ℝ q}, z ∈ J.toSet →
      (fun i => z i / α j) ∈ (over J).toSet := by
    intro q J z hz
    simp only [over, Interval.materialise_eq]
    refine Interval.quotient_outer _ _ (fun _ => ?_) hz fun _ => ha j
    exact Bool.or_eq_true _ _ |>.mp hj
  -- a multiple of `g_j`, the factor known to within one entry of a box
  have hgj : ∀ {q : ℕ} {J : Interval (Vec 𝕋 q)} {z : Vec ℝ q} (l : Fin q), z ∈ J.toSet →
      (fun i => toReal (Z.G j i) * z l) ∈ (gj.times (step_spreadCoraFloat n J l)).toSet := by
    intro q J z l hz
    exact Interval.times_outer _ _ ⟨toRealVec (Z.G j), Interval.mem_point _, fun _ => z l,
      fun _ => hz l, rfl⟩
  have hC : ∀ {J : Interval (Vec 𝕋 n)} {z : Vec ℝ n}, z ∈ J.toSet →
      (fun _ => toRealVec c ⬝ᵥ z) ∈ (Interval.mtimesIntervalMat C J).toSet := fun hz =>
    aux_mem_mul (Interval.mem_point (α := Mat 𝕋 1 n) fun _ => c) hz
  set γ : ℝ := Real.Zonotope.coefficient (toReal s) (toRealVec c ⬝ᵥ x - m) with hγ
  have hγs : γ * toReal s = toRealVec c ⬝ᵥ x - m := by
    rw [mul_comm]
    exact Real.Zonotope.mul_coefficient hs
  refine Zonotope.ofEntryBounds_outer
    ⟨Z.h, fun i => toRealVec Z.c i +
        toReal (Z.G j i) * ((m - toRealVec c ⬝ᵥ toRealVec Z.c) / α j),
      fun l => if l = j then fun i => toReal (Z.G j i) * (toReal s / α j)
        else fun i => toReal (Z.G l i) - (toReal (Z.G j i) * (α l / α j) + 0)⟩ _ ?_ ?_
    ⟨_, ⟨fun l => if l = j then γ else β l, ?_, rfl⟩,
      e - fun i => toReal (Z.G j i) * ((toRealVec c ⬝ᵥ e) / α j), ?_, ?_⟩
  · -- the center
    exact Interval.plus_outer _ _ (Set.add_mem_add (Interval.mem_point Z.c)
      (hgj 0 (hover (Interval.minus_outer _ _ (Set.sub_mem_sub hm (hC (Interval.mem_point Z.c)))))))
  · -- the generator `j`, and the others less their share along it
    intro i l
    show toReal ((G l).inf i) ≤ _ ∧ _ ≤ toReal ((G l).sup i)
    by_cases hl : l = j
    · simp only [G, hl, if_true]
      exact hgj 0 (hover (Interval.mem_point fun _ : Fin 1 => s)) i
    · simp only [G, hl, if_false]
      have h0 : (0 : Vec ℝ n) ∈ (Interval.origin n : Interval (Vec 𝕋 n)).toSet := by
        rw [Interval.origin_exact]
        exact Set.mem_singleton _
      exact Interval.minus_outer _ _ (Set.sub_mem_sub (Interval.mem_point (Z.G l))
        (Interval.plus_outer _ _ (Set.add_mem_add (hgj l (hover ha)) h0))) i
  · intro l
    by_cases hl : l = j
    · simpa [hl] using Real.Zonotope.abs_coefficient_le_one (le_trans (abs_nonneg _) hs) hs
    · simpa [hl] using hβ l
  · -- the error box, less its share along `g_j`
    exact Interval.minus_outer _ _ (Set.sub_mem_sub he (hgj 0 (hover (hC he))))
  · -- the coefficient of `g_j` is what the strip leaves
    have hsum : toRealVec c ⬝ᵥ x = toRealVec c ⬝ᵥ toRealVec Z.c + ∑ l, β l * α l +
        toRealVec c ⬝ᵥ e := by
      rw [hxdef, dotProduct_add, dotProduct_add, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul, hα]
    have hsplit : ∀ f : Fin Z.h → ℝ, ∑ l, f l = f j + ∑ l ∈ Finset.univ.erase j, f l :=
      fun f => (Finset.add_sum_erase _ f (Finset.mem_univ j)).symm
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hxdef]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsplit fun l => β l * toRealVec (Z.G l) i, hsplit]
    -- the other generators, each less its share along `g_j`
    have hrest : ∑ l ∈ Finset.univ.erase j, (if l = j then γ else β l) *
        (if l = j then fun i => toReal (Z.G j i) * (toReal s / α j)
          else fun i => toReal (Z.G l i) - (toReal (Z.G j i) * (α l / α j) + 0)) i =
        ∑ l ∈ Finset.univ.erase j, β l * toRealVec (Z.G l) i -
          toReal (Z.G j i) * ((∑ l ∈ Finset.univ.erase j, β l * α l) / α j) := by
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [if_neg (Finset.ne_of_mem_erase hl), if_neg (Finset.ne_of_mem_erase hl)]
      simp only [toRealVec]
      ring
    rw [hrest]
    simp only [if_true]
    rw [hsplit fun l => β l * α l] at hsum
    have hβj : β j = (m + γ * toReal s - toRealVec c ⬝ᵥ toRealVec Z.c - toRealVec c ⬝ᵥ e -
        ∑ l ∈ Finset.univ.erase j, β l * α l) / α j := by
      rw [eq_div_iff hαj]
      linarith
    rw [hβj]
    simp only [toRealVec]
    ring

/-- The width of the strips holds the noise about its center. -/
private theorem aux_stripWidths (V : Zonotope (Vec 𝕋 p)) {v : Vec ℝ p} (hv : v ∈ V.toSet)
    (i : Fin p) : -- --- CONCL ---
    |v i - toReal (V.c i)| ≤ toReal (step_stripWidthsCoraFloat V i) := by -- --- PROOF ---
  obtain ⟨β, e, hβ, he, rfl⟩ := aux_exists_coefficients hv
  have he' : |e i| ≤ toReal (V.I_error.normMag i) := by
    have h : toReal (V.I_error.inf i) ≤ e i ∧ e i ≤ toReal (V.I_error.sup i) := he i
    simp only [Interval.normMag, toReal_maximum, toReal_absolute]
    exact abs_le_max_abs_abs h.1 h.2
  have hG : |∑ l, β l * toReal (V.G l i)| ≤ toReal (sumUp fun l => absolute (V.G l i)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
    refine Finset.sum_le_sum fun l _ => ?_
    rw [toReal_absolute, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hβ l)
  refine le_trans ?_ ((add_le_add hG he').trans (add_le_addUp _ _))
  have : ((toRealVec V.c + ∑ l, β l • toRealVec (V.G l)) + e) i - toReal (V.c i) =
      ∑ l, β l * toReal (V.G l i) + e i := by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toRealVec]
    ring
  rw [this]
  exact abs_add_le _ _

/-- A state that every pass keeps is kept by all of them. -/
private theorem aux_foldl {ι : Type} (f : Zonotope (Vec 𝕋 n) → ι → Zonotope (Vec 𝕋 n))
    {x : Vec ℝ n} (hf : ∀ R i, x ∈ R.toSet → x ∈ (f R i).toSet) (l : List ι) :
    ∀ {Z : Zonotope (Vec 𝕋 n)}, x ∈ Z.toSet → x ∈ (l.foldl f Z).toSet := by
  induction l with
  | nil => exact fun h => h
  | cons i l ih => exact fun h => ih (hf _ i h)

/-- The cut of a step holds the state that meets the strips. -/
private theorem aux_cut (C : Mat 𝕋 p n) (σ : Vec 𝕋 p) (cut : LinearSysDT.ObserveStripCutCora 𝕋 n p)
    (k : ℕ) (Z : Zonotope (Vec 𝕋 n)) (Y : Interval (Vec 𝕋 p)) {x : Vec ℝ n} {m : Vec ℝ p}
    (hx : x ∈ Z.toSet) (hm : m ∈ Y.toSet)
    (hs : ∀ i, |(toRealMat C *ᵥ x) i - m i| ≤ toReal (σ i)) : -- --- CONCL ---
    x ∈ (step_cutCoraFloat C σ cut k Z Y).toSet := by -- --- PROOF ---
  -- the strips one by one, at any gains
  have hone : ∀ gain, x ∈ (step_cutOneByOneCoraFloat C σ gain Z Y).toSet := fun gain => by
    refine aux_foldl _ (fun R i hR => ?_) _ hx
    rw [Zonotope.materialise_eq]
    exact aux_intersectStrip _ _ _ _ R (m := fun _ => m i) hR (fun _ => hm i) fun _ => hs i
  unfold step_cutCoraFloat
  split
  · exact hone _
  · exact hone _
  · rw [Zonotope.materialise_eq]
    exact aux_intersectStrip _ _ _ _ Z hx hm hs
  · refine aux_foldl _ (fun R i hR => ?_) _ hx
    split
    · split_ifs with h
      · rw [Zonotope.materialise_eq]
        exact aux_bravo _ _ _ R _ hR (fun _ => hm i) (hs i)
      · exact hR
    · exact hR

/-- The estimates after the first hold the states after the first. -/
private theorem aux_run (A : Mat 𝕋 n n)
    (cut : ℕ → Zonotope (Vec 𝕋 n) → Interval (Vec 𝕋 p) → Zonotope (Vec 𝕋 n))
    (W : Zonotope (Vec 𝕋 n)) (cV : Vec 𝕋 p) (ρ : ℕ) (x w : ℕ → Vec ℝ n) (z : ℕ → Vec ℝ p)
    (hw : ∀ k, w k ∈ W.toSet)
    (hcut : ∀ (j k : ℕ) (Z : Zonotope (Vec 𝕋 n)) (Y : Interval (Vec 𝕋 p)), x j ∈ Z.toSet →
      z j ∈ Y.toSet →
      x j ∈ (cut k Z (Y.minus (Interval.point cV))).toSet) : -- --- CONCL ---
    ∀ (yd : List (Interval (Vec 𝕋 p) × Interval (Vec 𝕋 n))) (j k : ℕ) (R : Zonotope (Vec 𝕋 n)),
      x j ∈ R.toSet →
      (∀ i Y δ, yd[i]? = some (Y, δ) → z (j + i + 1) ∈ Y.toSet ∧
        x (j + i + 1) - (toRealMat A *ᵥ x (j + i) + w (j + i)) ∈ δ.toSet) →
      ∀ i R', (step_runCoraFloat A cut W cV ρ k R yd)[i]? = some R' →
        x (j + i + 1) ∈ R'.toSet := by -- --- PROOF ---
  intro yd
  induction yd with
  | nil => intro j k R _ _ i R' h; simp [step_runCoraFloat] at h
  | cons yd₀ rest ih =>
    obtain ⟨Y, δ⟩ := yd₀
    intro j k R hR hyd i R' h
    obtain ⟨hz, hδ⟩ := hyd 0 Y δ rfl
    -- the prediction `A R + δ + W` holds the next state, and so do its cut and its reduction
    have hpred : x (j + 1) ∈ (Zonotope.plus (Zonotope.plus (Zonotope.mtimes A R)
        (Zonotope.pointIn δ)) W).toSet := by
      refine Zonotope.plus_outer _ _ ⟨_, Zonotope.plus_outer _ _
        ⟨_, Zonotope.mtimes_outer A R ⟨_, hR, rfl⟩, _, Zonotope.mem_pointIn δ hδ, rfl⟩,
        _, hw j, ?_⟩
      show toRealMat A *ᵥ x j + (x (j + 1) - (toRealMat A *ᵥ x j + w j)) + w j = x (j + 1)
      abel
    rw [step_runCoraFloat] at h
    simp only [Zonotope.materialise_eq] at h
    -- the estimate `R₁` of the step, and the rest of the run from it
    set R₁ := Zonotope.reduceGirard (cut k (Zonotope.plus (Zonotope.plus (Zonotope.mtimes A R)
      (Zonotope.pointIn δ)) W) (Y.minus (Interval.point cV))) ρ with hR₁
    have h1 : x (j + 1) ∈ R₁.toSet := Zonotope.reduceGirard_outer _ _ (hcut _ _ _ _ hpred hz)
    cases i with
    | zero =>
      obtain rfl : R₁ = R' := by simpa using h
      exact h1
    | succ i =>
      have h2 := ih (j + 1) (k + 1) R₁ h1 (fun i Y δ hi => by
        have := hyd (i + 1) Y δ hi
        rwa [show j + (i + 1) = j + 1 + i by omega] at this) i R' (by simpa using h)
      rwa [show j + (i + 1) + 1 = j + 1 + i + 1 by omega]

end LinearSysDT


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.observeStripBasedCoraFloat_outer (A : Mat 𝕋 n n) (C : Mat 𝕋 p n)
    (cut : LinearSysDT.ObserveStripCutCora 𝕋 n p) (X₀ W : Zonotope (Vec 𝕋 n))
    (V : Zonotope (Vec 𝕋 p)) (ρ : ℕ) (y : List (Interval (Vec 𝕋 p)))
    (d : List (Interval (Vec 𝕋 n))) (x w : ℕ → Vec ℝ n) (v : ℕ → Vec ℝ p) (h0 : x 0 ∈ X₀.toSet)
    (hw : ∀ k, w k ∈ W.toSet) (hv : ∀ k, v k ∈ V.toSet)
    (hstep : ∀ k δ, d[k]? = some δ → x (k + 1) - (toRealMat A *ᵥ x k + w k) ∈ δ.toSet)
    (hy : ∀ k Y, y[k]? = some Y → toRealMat C *ᵥ x k + v k ∈ Y.toSet) (k : ℕ)
    (R : Zonotope (Vec 𝕋 n))
    (hR : (LinearSysDT.observeStripBasedCoraFloat A C cut X₀ W V ρ y d)[k]? =
      some R) : -- --- CONCL ---
    x k ∈ R.toSet := by -- --- PROOF ---
  -- every cut holds the state whose measurement lies in the box
  have hcut : ∀ (j k : ℕ) (Z : Zonotope (Vec 𝕋 n)) (Y : Interval (Vec 𝕋 p)),
      x j ∈ Z.toSet → toRealMat C *ᵥ x j + v j ∈ Y.toSet →
      x j ∈ (LinearSysDT.step_cutCoraFloat C (LinearSysDT.step_stripWidthsCoraFloat V) cut k Z
        (Y.minus (Interval.point V.c))).toSet := by
    intro j k Z Y hZ hY
    refine LinearSysDT.aux_cut C _ cut k Z _ hZ
      (Interval.minus_outer _ _ (Set.sub_mem_sub hY (Interval.mem_point V.c))) fun i => ?_
    have h := LinearSysDT.aux_stripWidths V (hv j) i
    rw [← abs_neg]
    refine le_of_eq_of_le (congrArg _ ?_) h
    show -((toRealMat C *ᵥ x j) i - ((toRealMat C *ᵥ x j) i + v j i - toReal (V.c i))) = _
    ring
  -- the first estimate, then the run from it
  cases y with
  | nil => simp [LinearSysDT.observeStripBasedCoraFloat] at hR
  | cons y₀ ys =>
    have h1 := hcut 0 0 X₀ y₀ h0 (hy 0 y₀ rfl)
    cases k with
    | zero =>
      obtain rfl := Option.some.inj hR
      exact h1
    | succ k =>
      have h2 := LinearSysDT.aux_run A _ W V.c ρ x w (fun j => toRealMat C *ᵥ x j + v j) hw hcut
        (ys.zip d) 0 1 _ h1 (fun i Y δ hi => ?_) k R hR
      · simpa using h2
      · obtain ⟨hY, hδ⟩ := List.getElem?_zip_eq_some.mp hi
        rw [Nat.zero_add]
        exact ⟨hy (i + 1) Y hY, hstep i δ hδ⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
