module

public import CORALean.NN.Theorems.VerifyFloatChildrenCover

@[expose] public section

/-!
# `SetBasedNet.verify`'s `VERIFIED` is sound at a sound dtype

At a sound dtype, a `VERIFIED` run of [1, Alg. 1] leaves no input of a case's box whose output lies
in a polytope of that case, up to the margin: some row of every such polytope is above it. The
invariant of the branch and bound is that every box in the queue is safe. A box of a batch is safe
when its children are: an input of it with a bad output keeps its polytope open, since the lower
bound (8) is at most the row at every output of the set (`step_lower` rounded down, the error box
read), so the check falsifies nothing it did not confirm and one child holds the input
(`SetBasedNet.verify_children_cover`). The queue runs empty only when every box left it in a batch.

## Inputs
* `enclose` – the network's output zonotope of an input zonotope
* `f` – the real network
* `Φ` – the network over floats, for the candidates
* `round32` – the rounding to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `c` – a case
* `l` – its box's lower end
* `u` – its box's upper end
* `z` – an input in the box
* `p` – a polytope of case `c`

## Hypotheses
* `hE` – `enclose` encloses `f`, sharing the input's weights
* `hv` – the run is `VERIFIED`
* `hl` – `l` is case `c`'s lower end
* `hu` – `u` is its upper end
* `hz` – `z` lies in the box `[l, u]`
* `hpc` – `p` is of case `c`

## Conclusion
* a row of `p` is above the margin at `f z`

## References
* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sound dtype does not round to nearest: `1 + 2⁻⁶⁴` rounds up above `1`. -/
private theorem SetBasedNet.aux_nearest : -- --- CONCL ---
    SetBasedNet.step_nearest (𝕋 := 𝕋) = false := by -- --- PROOF ---
  unfold SetBasedNet.step_nearest
  cases h : le (addUp (one : 𝕋) strictMargin) one
  · rfl
  · have h1 := toReal_le_of_le h
    have h2 := add_le_addUp (one : 𝕋) strictMargin
    have h3 := toReal_strictMargin_pos (𝕋 := 𝕋)
    rw [toReal_one] at h1 h2
    linarith

/-- An entry of a vector built entry by entry. -/
private theorem SetBasedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- The center and radii of a box hold it. -/
private theorem SetBasedNet.aux_box (l u : Vector 𝕋 n) (j : Fin n) : -- --- CONCL ---
    toReal ((SetBasedNet.step_box l u).1.get j) - toReal ((SetBasedNet.step_box l u).2.get j) ≤
        toReal (l.get j) ∧
      toReal (u.get j) ≤
        toReal ((SetBasedNet.step_box l u).1.get j) +
          toReal ((SetBasedNet.step_box l u).2.get j) := by -- --- PROOF ---
  simp only [SetBasedNet.step_box, SetBasedNet.aux_nearest, Bool.false_eq_true, if_false,
    SetBasedNet.aux_get_ofFn, toReal_half]
  have h1 := add_le_addUp (u.get j) (l.get j)
  have h2 := addDown_le_add (u.get j) (l.get j)
  have h3 := sub_le_subUp (u.get j) (l.get j)
  have h4 := sub_le_subUp (addUp (u.get j) (l.get j)) (addDown (u.get j) (l.get j))
  have h5 := add_le_addUp (subUp (u.get j) (l.get j))
    (subUp (addUp (u.get j) (l.get j)) (addDown (u.get j) (l.get j)))
  constructor <;> linarith

/-- A point within `r` of `c` is `c + r s` for an `s` in `[-1, 1]`. -/
private theorem SetBasedNet.aux_scale {t c r : ℝ} (h : |t - c| ≤ r) : -- --- CONCL ---
    ∃ s : ℝ, |s| ≤ 1 ∧ t = c + r * s := by -- --- PROOF ---
  rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with hr | hr
  · refine ⟨0, by simp, ?_⟩
    rw [← hr] at h
    have := abs_nonpos_iff.mp h
    linarith
  · refine ⟨(t - c) / r, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact h
    · field_simp
      ring

/-- The error box bounds `|a e|` by `Σ_j |a_j| ρ_j`. -/
private theorem SetBasedNet.aux_errorBound (I : Interval (Vec 𝕋 k)) (a : Vec 𝕋 k) {e : Vec ℝ k}
    (he : e ∈ I.toSet) : -- --- CONCL ---
    |∑ j, toReal (a j) * e j| ≤ toReal (SetBasedNet.step_errorBound I a) := by -- --- PROOF ---
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
  refine Finset.sum_le_sum fun j _ => ?_
  have hρ : |e j| ≤ toReal (maximum (I.sup j) (neg (I.inf j))) := by
    have h1 : toReal (I.inf j) ≤ e j := (he j).1
    have h2 : e j ≤ toReal (I.sup j) := (he j).2
    rw [toReal_maximum, toReal_neg, abs_le]
    constructor
    · linarith [le_max_right (toReal (I.sup j)) (-toReal (I.inf j))]
    · linarith [le_max_left (toReal (I.sup j)) (-toReal (I.inf j))]
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mulUp _ _)
  rw [toReal_absolute]
  exact mul_le_mul_of_nonneg_left hρ (abs_nonneg _)

/-- The safety of a box `(x, r)` of case `c`: every input in it has, for each polytope of case `c`,
a row above the margin at its output. -/
private def SetBasedNet.aux_Safe (f : Vec ℝ n → Vec ℝ k) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (margin : 𝕋) (B : Vector 𝕋 n × Vector 𝕋 n × ℕ) :
    Prop :=
  ∀ z : Vec ℝ n, (∀ j, |z j - toReal (B.1.get j)| ≤ toReal (B.2.1.get j)) → ∀ p, pc p = B.2.2 →
    ∃ i, toReal margin < ∑ j, toReal (A p i j) * f z j - toReal (b p i)

/-- Entry `i K + r` of lists of length `K` joined is entry `r` of list `i`. -/
private theorem SetBasedNet.aux_flatMap {α β : Type} (G : β → List α) (hG : ∀ x, (G x).length = K)
    (l : List β) (i r : ℕ) (hr : r < K) : -- --- CONCL ---
    (l.flatMap G)[i * K + r]? = l[i]?.bind fun x => (G x)[r]? := by -- --- PROOF ---
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [zero_mul, zero_add, List.getElem?_append_left (by rw [hG]; exact hr)]
      simp
    | succ i =>
      have e : (i + 1) * K + r = (G x).length + (i * K + r) := by rw [hG]; ring
      rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ih]
      simp

/-- The lower bound (8) of row `r` of polytope `p` is at most the row at every point of `Y`. -/
private theorem SetBasedNet.aux_lower (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (Y : Zonotope (Vec 𝕋 k)) (p : Fin P) (r : Fin K) {γ : Fin Y.h → ℝ} {y : Vec ℝ k}
    (hY : Y.ContainsAt γ y) : -- --- CONCL ---
    toReal ((SetBasedNet.step_lower A b Y).getD (p.val * K + r.val) zero) ≤
      ∑ j, toReal (A p r j) * y j - toReal (b p r) := by -- --- PROOF ---
  -- the entry of row `r` of polytope `p`
  unfold SetBasedNet.step_lower
  simp only [SetBasedNet.aux_nearest, Bool.false_eq_true, if_false]
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    SetBasedNet.aux_flatMap _ (fun _ => by simp) _ _ _ r.isLt]
  have hp : (List.finRange P)[p.val]? = some p := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
    rfl
  have hr : (List.finRange K)[r.val]? = some r := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
    rfl
  simp only [hp, hr, List.getElem?_map, Option.bind_some, Option.map_some, Option.getD_some]
  obtain ⟨hγ, e, he, hy⟩ := hY
  set gens := sumUp fun g : Fin Y.h => maximum (absolute (dotUp (Y.G g) (A p r)))
    (absolute (dotDown (Y.G g) (A p r)))
  -- the row at `y`: the center's, the generators' and the error's parts
  have hsplit : ∑ j, toReal (A p r j) * y j = ∑ j, toReal (Y.c j) * toReal (A p r j) +
      ∑ g, (∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g + ∑ j, toReal (A p r j) * e j := by
    simp only [hy, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j g => toReal (A p r j) * (toReal (Y.G g j) * γ g))]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hc := dotDown_le Y.c (A p r)
  have hE := abs_le.mp (SetBasedNet.aux_errorBound Y.I_error (A p r) he)
  -- each generator's part at least minus its larger rounded absolute value
  have hg : -toReal gens ≤ ∑ g, (∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g := by
    refine le_trans (neg_le_neg (sum_le_sumUp _)) ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have hu := le_dotUp (Y.G g) (A p r)
    have hd := dotDown_le (Y.G g) (A p r)
    have hγg := abs_le.mp (hγ g)
    -- the exact weight lies between its two roundings
    rw [toReal_maximum, toReal_absolute, toReal_absolute]
    have hm : |∑ j, toReal (Y.G g j) * toReal (A p r j)| ≤
        max |toReal (dotUp (Y.G g) (A p r))| |toReal (dotDown (Y.G g) (A p r))| := by
      rw [abs_le]
      constructor
      · linarith [le_max_right |toReal (dotUp (Y.G g) (A p r))| |toReal (dotDown (Y.G g) (A p r))|,
          neg_abs_le (toReal (dotDown (Y.G g) (A p r)))]
      · linarith [le_max_left |toReal (dotUp (Y.G g) (A p r))| |toReal (dotDown (Y.G g) (A p r))|,
          le_abs_self (toReal (dotUp (Y.G g) (A p r)))]
    have := abs_le.mp hm
    have h1 : -|∑ j, toReal (Y.G g j) * toReal (A p r j)| ≤
        (∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g := by
      have : |(∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g| ≤
          |∑ j, toReal (Y.G g j) * toReal (A p r j)| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hγ g)
      linarith [neg_abs_le ((∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g)]
    linarith
  -- the three subtractions rounded down
  have h1 := subDown_le_sub (dotDown Y.c (A p r)) gens
  have h2 := subDown_le_sub (subDown (dotDown Y.c (A p r)) gens) (b p r)
  have h3 := subDown_le_sub (subDown (subDown (dotDown Y.c (A p r)) gens) (b p r))
    (SetBasedNet.step_errorBound Y.I_error (A p r))
  rw [hsplit]
  linarith [hE.1]

/-- A point of a box is the box's input zonotope at weights in `[-1, 1]`. -/
private theorem SetBasedNet.aux_input {x r : Vector 𝕋 n} {z : Vec ℝ n}
    (hz : ∀ j, |z j - toReal (x.get j)| ≤ toReal (r.get j)) : -- --- CONCL ---
    ∃ β : ℕ → ℝ, (∀ g, |β g| ≤ 1) ∧ (∀ j : Fin n, z j = toReal (x.get j) + toReal (r.get j) * β j) ∧
      (SetBasedNet.step_input x r).ContainsAt (fun j => β j.1) z := by -- --- PROOF ---
  choose σ hσ using fun j => SetBasedNet.aux_scale (hz j)
  let β : ℕ → ℝ := fun g => if h : g < n then σ ⟨g, h⟩ else 0
  have hβ : ∀ g, |β g| ≤ 1 := fun g => by
    simp only [β]
    split_ifs
    · exact (hσ _).1
    · simp
  have hzβ : ∀ j : Fin n, z j = toReal (x.get j) + toReal (r.get j) * β j := fun j => by
    simp only [β, dif_pos j.isLt]
    exact (hσ j).2
  refine ⟨β, hβ, hzβ, fun j => hβ j, 0, fun j => ?_, fun i => ?_⟩
  · show toReal (zero : 𝕋) ≤ 0 ∧ 0 ≤ toReal (zero : 𝕋)
    rw [toReal_zero]
    exact ⟨le_rfl, le_rfl⟩
  · show z i = toReal (x.get i) + ∑ g : Fin n, toReal (if g = i then r.get g else zero) * β g + 0
    rw [Finset.sum_eq_single i (fun g _ hg => by rw [if_neg hg, toReal_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, add_zero]
    exact hzβ i

/-- A set whose output meets every row of polytope `p` of its case, up to the margin, keeps `p`
open. -/
private theorem SetBasedNet.aux_open (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (pc : Fin P → ℕ) (margin : 𝕋) (Y : Zonotope (Vec 𝕋 k)) {γ : Fin Y.h → ℝ} {y : Vec ℝ k}
    (hY : Y.ContainsAt γ y) {p : Fin P} {c : ℕ} (hpc : pc p = c)
    (hbad : ∀ i, ∑ j, toReal (A p i j) * y j - toReal (b p i) ≤ toReal margin) : -- --- CONCL ---
    (SetBasedNet.step_excluded K margin pc (SetBasedNet.step_lower A b Y) c).getD p.val true =
      false := by -- --- PROOF ---
  unfold SetBasedNet.step_excluded
  have hp : (List.finRange P)[p.val]? = some p := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
    rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hp]
  simp only [Option.map_some, Option.getD_some, hpc, bne_self_eq_false, Bool.or_false,
    List.any_eq_false, List.mem_finRange, true_implies, Bool.not_eq_true]
  intro i
  cases h : ltStrict margin ((SetBasedNet.step_lower A b Y).getD (p.val * K + i.val) zero)
  · rfl
  · have h1 := toReal_lt_of_ltStrict h
    have h2 := SetBasedNet.aux_lower A b Y p i hY
    linarith [hbad i]

/-- An entry read as `false`, the default `true`, is in the list. -/
private theorem SetBasedNet.aux_memFalse {l : List Bool} {i : ℕ}
    (h : l.getD i true = false) : -- --- CONCL ---
    false ∈ l := by -- --- PROOF ---
  rw [List.getD_eq_getElem?_getD] at h
  cases hi : l[i]? with
  | none => rw [hi] at h; exact absurd h (by simp)
  | some v =>
    rw [hi, Option.getD_some] at h
    subst h
    exact List.mem_of_getElem? hi

/-- Sets computed from a batch, zipped back with it, are the batch mapped. -/
private theorem SetBasedNet.aux_zipMap {α β γ δ : Type} (l : List α) (F : α → β) (G : β → γ)
    (H : α × β × γ → δ) :
    (l.zip ((l.map F).zip ((l.map F).map G))).map H = l.map fun a => H (a, F a, G (F a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- A batch whose run confirms nothing is safe when its children are. -/
private theorem SetBasedNet.aux_batch {enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)}
    {f : Vec ℝ n → Vec ℝ k} (hE : SetBasedNet.EnclosesSharing enclose f)
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (batch : List (Vector 𝕋 n × Vector 𝕋 n × ℕ))
    (hfound : (SetBasedNet.step_batch enclose Φ round32 lo hi A b pc o batch).1 = none)
    (hkids : ∀ B ∈ (SetBasedNet.step_batch enclose Φ round32 lo hi A b pc o batch).2.1,
      SetBasedNet.aux_Safe f A b pc o.margin B) : -- --- CONCL ---
    ∀ B ∈ batch, SetBasedNet.aux_Safe f A b pc o.margin B := by -- --- PROOF ---
  obtain ⟨R, hR⟩ : ∃ R, R = SetBasedNet.step_batch enclose Φ round32 lo hi A b pc o batch :=
    ⟨_, rfl⟩
  rw [← hR] at hfound hkids
  unfold SetBasedNet.step_batch at hR
  simp only [SetBasedNet.aux_nearest, Bool.false_eq_true, if_false] at hR
  rw [SetBasedNet.aux_zipMap] at hR
  -- an input of a batch set with a bad output keeps its polytope open
  intro B hB z hz p hpc
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  obtain ⟨β, hβ, hzβ, hX⟩ := SetBasedNet.aux_input hz
  obtain ⟨hh, γ, hγ, hγβ, hY⟩ := hE _ β z hβ hX
  have hY' : ((enclose (SetBasedNet.step_input B.1 B.2.1)).materialise).ContainsAt
      (fun g => γ g.1) (f z) := by rw [Zonotope.materialise_eq]; exact hY
  have hopen := SetBasedNet.aux_open A b pc o.margin _ hY' hpc hcon
  -- so a child holds it
  obtain ⟨xc, rc, hchild, hcov⟩ := SetBasedNet.verify_children_cover o hE A b B.1 B.2.1 B.2.2
    ((enclose (SetBasedNet.step_input B.1 B.2.1)).materialise) _ hβ hzβ
    (by rw [Zonotope.materialise_eq]; exact hh) hγ hγβ hY' hopen hcon
  -- which the batch hands on, since it confirms nothing
  split at hR
  · rw [hR] at hfound
    exact absurd hfound (by simp)
  split at hR
  · rw [hR] at hfound
    exact absurd hfound (by simp)
  rw [hR] at hkids
  obtain ⟨i, hi⟩ := hkids (xc, rc, B.2.2) (List.mem_filterMap.mpr ⟨some (xc, rc, B.2.2),
    List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨B, hB, rfl⟩,
      List.any_eq_true.mpr ⟨false, SetBasedNet.aux_memFalse hopen, rfl⟩⟩, hchild⟩, rfl⟩)
    z hcov p hpc
  linarith [hcon i]

/-- A `VERIFIED` branch and bound from a run not yet verified leaves its queue safe. -/
private theorem SetBasedNet.aux_branch {enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)}
    {f : Vec ℝ n → Vec ℝ k} (hE : SetBasedNet.EnclosesSharing enclose f)
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) : -- --- CONCL ---
    ∀ fuel (run : SetBasedNet.VerifyRun 𝕋 n k) Q, run.verified = false →
      (SetBasedNet.step_branch enclose Φ round32 lo hi A b pc o run fuel Q).verified = true →
        ∀ B ∈ Q, SetBasedNet.aux_Safe f A b pc o.margin B := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero =>
    intro run Q hrun hv
    cases Q with
    | nil => simp
    | cons B Q =>
      simp only [SetBasedNet.step_branch] at hv
      rw [hrun] at hv
      exact absurd hv (by simp)
  | succ fuel ih =>
    intro run Q hrun hv
    cases Q with
    | nil => simp
    | cons B0 Q0 =>
      simp only [SetBasedNet.step_branch] at hv
      -- the batch taken and the boxes kept
      generalize B0 :: Q0 = Q at hv ⊢
      generalize (if o.halfHalf = true then _ else List.range (min o.batch Q.length)) = idx at hv
      generalize hR : SetBasedNet.step_batch enclose Φ round32 lo hi A b pc o
        (List.filterMap (fun x => Q[x]?) idx) = R at hv
      split at hv
      · rw [hrun] at hv
        exact absurd hv (by simp)
      rename_i hfound
      -- the queue after the batch is safe, so the kids, the kept boxes and the batch are
      have hsafe := ih _ _ (by exact hrun) hv
      have hkids : ∀ B ∈ R.2.1, SetBasedNet.aux_Safe f A b pc o.margin B := fun B hB =>
        hsafe B (by split_ifs <;> exact List.mem_append.mpr (by simp only [hB, true_or, or_true]))
      have hkeep : ∀ B ∈ List.filterMap (fun x => Q[x]?)
          (List.filter (fun x => decide (x ∉ idx)) (List.range Q.length)),
          SetBasedNet.aux_Safe f A b pc o.margin B := fun B hB =>
        hsafe B (by split_ifs <;> exact List.mem_append.mpr (by simp only [hB, true_or, or_true]))
      have hbatch := SetBasedNet.aux_batch hE Φ round32 lo hi A b pc o _ (hR ▸ hfound)
        (hR ▸ hkids)
      intro B hB
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
      by_cases hidx : i ∈ idx
      · exact hbatch _ (List.mem_filterMap.mpr ⟨i, hidx, List.getElem?_eq_getElem hi⟩)
      · exact hkeep _ (List.mem_filterMap.mpr ⟨i, List.mem_filter.mpr
          ⟨List.mem_range.mpr hi, by simpa using hidx⟩, List.getElem?_eq_getElem hi⟩)


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_verified {enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)}
    {f : Vec ℝ n → Vec ℝ k} (hE : SetBasedNet.EnclosesSharing enclose f)
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋)
    (hv : (SetBasedNet.verify enclose Φ round32 lo hi A b pc o).verified = true) {c : ℕ}
    {l u : Vec 𝕋 n} (hl : lo[c]? = some l) (hu : hi[c]? = some u) {z : Vec ℝ n}
    (hz : ∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    ∃ i, toReal o.margin < ∑ j, toReal (A p i j) * f z j - toReal (b p i) := by -- --- PROOF ---
  unfold SetBasedNet.verify at hv
  generalize hroots : List.map _ ((lo.zip hi).zipIdx) = roots at hv
  -- the run is a branch and bound from a run not yet verified, so the roots are safe
  have hbr : ∀ fuel (run : SetBasedNet.VerifyRun 𝕋 n k), run.verified = false →
      (SetBasedNet.step_branch enclose Φ round32 lo hi A b pc o
        { run with iterations := 0, queuePeak := roots.length } fuel roots).verified = true →
      ∀ B ∈ roots, SetBasedNet.aux_Safe f A b pc o.margin B :=
    fun fuel run hr h => SetBasedNet.aux_branch hE Φ round32 lo hi A b pc o fuel
      { run with iterations := 0, queuePeak := roots.length } roots hr h
  have hsafe : ∀ B ∈ roots, SetBasedNet.aux_Safe f A b pc o.margin B := by
    dsimp only at hv
    generalize hfirst : (if (o.attackFirst && o.rootCheckFirst) = true then _ else _) = first
      at hv
    -- the root check's batch, if it verified
    have hF : first.verified = true → ∀ B ∈ roots, SetBasedNet.aux_Safe f A b pc o.margin B := by
      intro h
      rw [← hfirst] at h
      split_ifs at h
      exact hbr 1 ⟨none, false, [], 0, 0, 0, 0, 0, 0, roots.length⟩ rfl h
    by_cases hd : (first.verified || first.falsified.isSome) = true
    · rw [if_pos hd] at hv
      exact hF hv
    rw [if_neg hd] at hv
    have hfv : first.verified = false := by
      cases h : first.verified
      · rfl
      · rw [h, Bool.true_or] at hd
        exact absurd rfl hd
    -- the attack's verdict is not verified; the branch and bound's is
    split at hv
    · exact absurd (hv.symm.trans hfv) (by simp)
    · split_ifs at hv
      · exact hbr _ _ hfv hv
      · exact hbr _ _ hfv hv
  -- the root of case `c` holds its box
  have hmem : ((l, u), c) ∈ (lo.zip hi).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_zip_eq_some, hl, hu]
  have hroot := hsafe _ (hroots ▸ List.mem_map_of_mem hmem)
  have hb := SetBasedNet.aux_box (Vector.ofFn l) (Vector.ofFn u)
  refine hroot z (fun j => ?_) p hpc
  have := hb j
  simp only [SetBasedNet.aux_get_ofFn] at this
  rw [abs_le]
  constructor <;> linarith [(hz j).1, (hz j).2]


end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
