module

public import Batteries.Data.Vector.Lemmas
public import CORALean.ContDynamics.NonlinParamSys.Operations.LinearizeSetsFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprExistsEvalSubEq
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatDerivMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatDom
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsMatOuter
public import CORALean.Global.Float.SumLeFoldlAddUp

@[expose] public section

/-!
# The linearization at every parameter lies in `linearizeSetsFloat`

An entry of `[∂f/∂x f]` or `∂f/∂u` at `(x✱, u✱, p)` is the one at the center of the parameters
plus the derivatives between them times `p - p✱` (mean value theorem). The derivatives are within
a radius of the middles of their ranges: the middles are the generators, the radii add up in the
rest.

## Inputs
* `prec` – precision of the elementary functions
* `f` – expression trees of the field
* `xs` – state of the expansion point
* `us` – input of the expansion point
* `ps` – parameter of the expansion point
* `P` – box of the parameters
* `p` – parameter of the run

## Hypotheses
* `hD` – model holds over the parameters
* `hDs` – model holds at their center
* `hps` – center in the box
* `hp` – parameter in the box

## Conclusion
* the matrices `[∂f/∂x f]` and `∂f/∂u` at the parameter lie in the two sets
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m q a b : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The kept entries, each once. -/
private theorem aux_entries (P : Fin a → Fin b → Bool) : -- --- CONCL ---
    ((List.finRange a).flatMap fun i =>
        ((List.finRange b).filter fun j => P i j).map (Prod.mk i)).Nodup ∧
      ∀ e : Fin a × Fin b, e ∈ ((List.finRange a).flatMap fun i =>
        ((List.finRange b).filter fun j => P i j).map (Prod.mk i)) ↔ P e.1 e.2 = true
      := by -- --- PROOF ---
  constructor
  · refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · exact ((List.nodup_finRange b).filter _).map fun _ _ h => (Prod.mk.inj h).2
    · refine (List.nodup_finRange a).imp fun {i j} hij p hi hj => hij ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hi
      obtain ⟨_, _, hp⟩ := List.mem_map.1 hj
      exact (Prod.mk.inj hp).1.symm
  · rintro ⟨i, j⟩
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, _, h, h1, h2⟩ => h1 ▸ h2 ▸ h, fun h => ⟨i, j, h, rfl, rfl⟩⟩

/-- A quotient within its bound, and the product back; a zero bound leaves zero. -/
private theorem aux_ratio {v c : ℝ} (h : |v| ≤ c) : -- --- CONCL ---
    |v / c| ≤ 1 ∧ v / c * c = v := by -- --- PROOF ---
  have hc : 0 ≤ c := (abs_nonneg _).trans h
  rcases hc.eq_or_lt with h0 | h0
  · have hv : v = 0 := abs_nonpos_iff.mp (h0 ▸ h)
    simp [hv]
  · exact ⟨by rw [abs_div, abs_of_pos h0]; exact (div_le_one h0).mpr h, div_mul_cancel₀ _ h0.ne'⟩

/-- The generators of the entries, each times its share, add up to what every entry leaves. -/
private theorem aux_own {entries : List (Fin a × Fin b)} (hn : entries.Nodup)
    {v r : Fin a → Fin b → ℝ} (h : ∀ i j, |v i j| ≤ r i j) {i : Fin a} {j : Fin b}
    (h0 : (i, j) ∉ entries → v i j = 0) : -- --- CONCL ---
    ∑ l : Fin entries.length, v entries[l].1 entries[l].2 / r entries[l].1 entries[l].2
      * (if (i, j) = entries[l] then r i j else 0) = v i j := by -- --- PROOF ---
  by_cases hij : (i, j) ∈ entries
  · obtain ⟨l, hl, he⟩ := List.getElem_of_mem hij
    rw [Finset.sum_eq_single ⟨l, hl⟩]
    · have he' : entries[(⟨l, hl⟩ : Fin entries.length)] = (i, j) := he
      rw [he', if_pos rfl]
      exact (aux_ratio (h i j)).2
    · intro l' _ hne
      rw [if_neg, mul_zero]
      intro h
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hn).mp (h.symm.trans he.symm)))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [h0 hij]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg, mul_zero]
    intro h
    exact hij (h ▸ List.getElem_mem l.2)

/-- A matrix and a last column within their bounds. -/
private theorem aux_join {Lo Hi : Mat 𝕋 a b} {l u : Vec 𝕋 a} {M : Mat ℝ a b} {w : Vec ℝ a}
    (hM : ∀ i j, toReal (Lo i j) ≤ M i j ∧ M i j ≤ toReal (Hi i j))
    (hw : ∀ i, toReal (l i) ≤ w i ∧ w i ≤ toReal (u i)) : -- --- CONCL ---
    (fun i => Fin.append (M i) fun _ : Fin 1 => w i : Mat ℝ a (b + 1))
      ∈ (⟨fun i => Fin.append (Lo i) fun _ : Fin 1 => l i,
        fun i => Fin.append (Hi i) fun _ : Fin 1 => u i⟩ : Interval (Mat 𝕋 a (b + 1))).toSet
      := by -- --- PROOF ---
  refine Real.Interval.mem_mat_iff.mpr fun i j => ?_
  show toReal (Fin.append (Lo i) (fun _ : Fin 1 => l i) j)
      ≤ Fin.append (M i) (fun _ : Fin 1 => w i) j
    ∧ Fin.append (M i) (fun _ : Fin 1 => w i) j
      ≤ toReal (Fin.append (Hi i) (fun _ : Fin 1 => u i) j)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left]; exact hM i j
  · simp only [Fin.append_right]; exact hw i

-- the lists of the generators, compared a number of times
set_option maxHeartbeats 200000 in
/-- A matrix at the center plus its derivatives times the parameters lies in the set. -/
private theorem aux_entrySets {C : Interval (Mat 𝕋 a b)} {D : Fin q → Interval (Mat 𝕋 a b)}
    {radii : Vec 𝕋 q} {C₀ : Mat ℝ a b} {D₀ : Fin q → Mat ℝ a b} {δ : Vec ℝ q}
    (hC : C₀ ∈ C.toSet) (hD : ∀ k, D₀ k ∈ (D k).toSet)
    (hδ : ∀ k, |δ k| ≤ toReal (radii k)) : -- --- CONCL ---
    (fun i j => C₀ i j + ∑ k, D₀ k i j * δ k : Mat ℝ a b)
      ∈ (NonlinParamSys.step_entrySets C D radii).toSet := by -- --- PROOF ---
  unfold NonlinParamSys.step_entrySets
  dsimp only
  rw [Zonotope.materialiseMat_eq]
  set E := Vector.ofFn fun k => (D k).materialiseMat with hE
  have hD' : ∀ k, D₀ k ∈ (E.get k).toSet := fun k => by
    rw [hE, Vector.get_ofFn, Interval.materialiseMat_eq]; exact hD k
  set mid : Fin q → Fin a → Fin b → 𝕋 := fun k i j =>
    half (addDown ((E.get k).inf i j) ((E.get k).sup i j)) with hmid
  set rad : Fin q → Fin a → Fin b → 𝕋 := fun k i j =>
    maximum (subUp ((E.get k).sup i j) (mid k i j))
      (subUp (mid k i j) ((E.get k).inf i j)) with hrad
  set R : Interval (Mat 𝕋 a b) := (Interval.point fun i j => (List.finRange q).foldl
    (fun s k => addUp s (mulUp (rad k i j) (radii k))) zero : Interval (Mat 𝕋 a b)).materialiseMat
    with hR
  set rest : Mat 𝕋 a b := R.sup with hrest
  have hrestv : ∀ i j, rest i j = (List.finRange q).foldl
      (fun s k => addUp s (mulUp (rad k i j) (radii k))) zero := fun i j => by
    rw [hrest, hR, Interval.materialiseMat_eq]; rfl
  set entries := (List.finRange a).flatMap fun i =>
    ((List.finRange b).filter fun j => !le (rest i j) zero).map (Prod.mk i) with hentries
  -- 1. what the middles leave is below the rest
  set left : Fin a → Fin b → ℝ := fun i j => ∑ k, (D₀ k i j - toReal (mid k i j)) * δ k with hleft
  have hle : ∀ i j, |left i j| ≤ toReal (rest i j) := by
    intro i j
    have h := sum_le_foldl_addUp (fun k => rad k i j) radii
      (v := fun k => |(D₀ k i j - toReal (mid k i j)) * δ k|) (fun k => by
        have hk := Real.Interval.mem_mat_iff.mp (hD' k) i j
        have h1 := sub_le_subUp ((E.get k).sup i j) (mid k i j)
        have h2 := sub_le_subUp (mid k i j) ((E.get k).inf i j)
        have hk1 : toReal ((E.get k).inf i j) ≤ D₀ k i j := hk.1
        have hk2 : D₀ k i j ≤ toReal ((E.get k).sup i j) := hk.2
        -- the derivative is within the radius of its middle
        have hr : |D₀ k i j - toReal (mid k i j)| ≤ toReal (rad k i j) := by
          have h3 := le_max_left (toReal (subUp ((E.get k).sup i j) (mid k i j)))
            (toReal (subUp (mid k i j) ((E.get k).inf i j)))
          have h4 := le_max_right (toReal (subUp ((E.get k).sup i j) (mid k i j)))
            (toReal (subUp (mid k i j) ((E.get k).inf i j)))
          rw [hrad, toReal_maximum, abs_le]
          exact ⟨by linarith, by linarith⟩
        rw [abs_mul]
        exact mul_le_mul hr (hδ k) (abs_nonneg _) ((abs_nonneg _).trans hr))
    rw [hrestv]
    exact (Finset.abs_sum_le_sum_abs _ _).trans h
  -- 2. the generators of the parameters and those of the entries
  obtain ⟨hnodup, hmem⟩ := aux_entries fun i j => !le (rest i j) zero
  rw [← hentries] at hnodup hmem
  set gen : Fin (q + entries.length) → Mat ℝ a b := Fin.append
    (fun k i j => toReal (mid k i j) * toReal (radii k))
    (fun l i j => if (i, j) = entries[l] then toReal (rest i j) else 0) with hgen
  set γ : Fin (q + entries.length) → ℝ := Fin.append (fun k => δ k / toReal (radii k))
    (fun l => left entries[l].1 entries[l].2 / toReal (rest entries[l].1 entries[l].2)) with hγ
  have hout := Zonotope.ofEntryBoundsMat_outer (⟨q + entries.length, C₀, gen⟩ :
      Real.Zonotope (Mat ℝ a b)) (Interval.point fun _ _ => zero : Interval (Mat 𝕋 a b))
    (cLo := C.inf) (cHi := C.sup)
    (GLo := Fin.append (fun k i j => mulDown (mid k i j) (radii k))
      (fun (l : Fin entries.length) i j => if (i, j) = entries[l] then rest i j else zero))
    (GHi := Fin.append (fun k i j => mulUp (mid k i j) (radii k))
      (fun (l : Fin entries.length) i j => if (i, j) = entries[l] then rest i j else zero))
    -- both blocks lie between their bounds
    (fun i j => Real.Interval.mem_mat_iff.mp hC i j) (fun k i j => by
      show _ ≤ gen k i j ∧ gen k i j ≤ _
      refine Fin.addCases (fun k => ?_) (fun l => ?_) k
      · simp only [hgen, Fin.append_left]
        exact ⟨mulDown_le_mul _ _, mul_le_mulUp _ _⟩
      · simp only [hgen, Fin.append_right]
        split_ifs
        · exact ⟨le_rfl, le_rfl⟩
        · rw [toReal_zero]; exact ⟨le_rfl, le_rfl⟩)
  -- the coefficients are within one, and the box adds nothing
  refine hout ⟨_, ⟨γ, fun k => ?_, rfl⟩, 0, ?_, ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun l => ?_) k
    · simp only [hγ, Fin.append_left]; exact (aux_ratio (hδ k)).1
    · simp only [hγ, Fin.append_right]; exact (aux_ratio (hle _ _)).1
  · refine Real.Interval.mem_mat_iff.mpr fun i j => ?_
    show toReal (zero : 𝕋) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
    rw [toReal_zero]
    exact ⟨le_rfl, le_rfl⟩
  · -- 3. the sum: the middles times the parameters, and one entry's rest
    funext i j
    show (C₀ + ∑ k, γ k • gen k + 0) i j = _
    simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Fin.sum_univ_add]
    simp only [hγ, hgen, Fin.append_left, Fin.append_right]
    have h1 : ∀ k, δ k / toReal (radii k) * (toReal (mid k i j) * toReal (radii k))
        = toReal (mid k i j) * δ k := fun k => by
      conv_rhs => rw [← (aux_ratio (hδ k)).2]
      ring
    have h2 : ∑ l : Fin entries.length, left entries[l].1 entries[l].2
        / toReal (rest entries[l].1 entries[l].2)
          * (if (i, j) = entries[l] then toReal (rest i j) else 0) = left i j := by
      refine aux_own hnodup (r := fun i j => toReal (rest i j)) hle fun hij => ?_
      -- an entry without a generator has no rest
      have hz : toReal (rest i j) ≤ 0 := by
        by_contra hcon
        refine hij ((hmem (i, j)).mpr ?_)
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        intro h
        have := toReal_le_of_le h
        rw [toReal_zero] at this
        exact hcon this
      exact abs_nonpos_iff.mp ((hle i j).trans hz)
    rw [Finset.sum_congr rfl fun k _ => h1 k, h2, hleft, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinParamSys.linearizeSetsFloat_mem [ToRat 𝕋] {prec : ℕ} {f : Fin n → DynExpr 𝕋}
    {xs : Vec 𝕋 n} {us : Vec 𝕋 m} {ps : Vec 𝕋 q} {P : Interval (Vec 𝕋 q)}
    (hD : (NonlinearSys.dynModelFloat prec n (m + q) f).dom (Interval.point xs)
      (Interval.append (Interval.point us) P) = true)
    (hDs : (NonlinearSys.dynModelFloat prec n (m + q) f).dom (Interval.point xs)
      (Interval.point (Fin.append us ps)) = true)
    (hps : toRealVec ps ∈ P.toSet) {p : Vec ℝ q} (hp : p ∈ P.toSet) : -- --- CONCL ---
    let u := Fin.append (toRealVec us) p
    let L := NonlinParamSys.linearizeSetsFloat (NonlinearSys.dynModelFloat prec n (m + q) f)
      xs us ps P
    (fun i => Fin.append (fun j : Fin n => ((f i).diff n j).eval (toRealVec xs) u)
        fun _ : Fin 1 => (f i).eval (toRealVec xs) u : Mat ℝ n (n + 1)) ∈ L.1.toSet ∧
      (fun i j => ((f i).diff n (n + (j : ℕ))).eval (toRealVec xs) u : Mat ℝ n m) ∈ L.2.toSet
      := by -- --- PROOF ---
  intro u L
  set fm := NonlinearSys.dynModelFloat prec n (m + q) f
  set X₀ : Interval (Vec 𝕋 n) := Interval.point xs
  set Vp : Interval (Vec 𝕋 (m + q)) := Interval.append (Interval.point us) P
  set V₀ : Interval (Vec 𝕋 (m + q)) := Interval.point (Fin.append us ps)
  set x₀ := toRealVec xs with hx₀
  set v : Vec ℝ (m + q) := Fin.append (toRealVec us) (toRealVec ps) with hv
  set δ : Vec ℝ q := p - toRealVec ps with hδ
  have hx : x₀ ∈ X₀.toSet := Interval.mem_point (α := Vec 𝕋 n) xs
  -- 1. the two inputs lie in the box, and so does the segment between them
  have happ : ∀ {w : Vec ℝ q}, w ∈ P.toSet →
      (Fin.append (toRealVec us) w : Vec ℝ (m + q))
        ∈ Vp.toSet := by
    intro w hw i
    show toReal (Fin.append (Interval.point us).inf P.inf i) ≤ Fin.append (toRealVec us) w i
      ∧ Fin.append (toRealVec us) w i ≤ toReal (Fin.append (Interval.point us).sup P.sup i)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact ⟨le_rfl, le_rfl⟩
    · simp only [Fin.append_right]; exact hw i
  have hsegu : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      v + s • (u - v) ∈ Vp.toSet := fun s hs =>
    (Interval.convex_toSet _).add_smul_sub_mem (happ hps) (happ hp) hs
  have hsegx : ∀ s : ℝ, x₀ + s • (x₀ - x₀) = x₀ := fun s => by simp
  -- 2. a tree between the two, by the derivatives of the parameters alone
  have hdiff : ∀ {e : DynExpr 𝕋}, (∀ y ∈ Vp.toSet, e.IsRegularAt x₀ y) → ∃ y ∈ Vp.toSet,
      e.eval x₀ u = e.eval x₀ v
        + ∑ k : Fin q, (e.diff n (n + (m + (k : ℕ)))).eval x₀ y * δ k := by
    intro e he
    obtain ⟨c, hc, h⟩ := DynExpr.exists_eval_sub_eq (e := e) (x := x₀) (x' := x₀) (u := u) (u' := v)
      fun s hs => by rw [hsegx]; exact he _ (hsegu s hs)
    refine ⟨_, hsegu c hc, ?_⟩
    rw [hsegx, Fin.sum_univ_add, Fin.sum_univ_add] at h
    have huv : ∀ j : Fin m, (u - v) (Fin.castAdd q j) = 0 := fun j => by
      simp only [Pi.sub_apply, u, hv, Fin.append_left, sub_self]
    have huv' : ∀ k : Fin q, (u - v) (Fin.natAdd m k) = δ k := fun k => by
      simp only [Pi.sub_apply, u, hv, Fin.append_right, hδ]
    simp only [Fin.append_left, Fin.append_right, sub_self, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, huv, huv', Fin.val_natAdd] at h
    linarith
  have hreg := fun (e : DynExpr 𝕋) (h : e.isRegularCheck prec X₀
    Vp = true) y hy =>
      (DynExpr.isRegularCheck_sound h).2 _ hx y hy
  obtain ⟨hreg0, hreg1, -⟩ := NonlinearSys.dynModelFloat_dom hD
  -- 3. the values at the center and the derivatives lie in the model's boxes
  have hpt : v ∈ V₀.toSet := by
    have h := Interval.mem_point (α := Vec 𝕋 (m + q)) (Fin.append us ps)
    have e : toRealVec (Fin.append us ps) = v := by
      funext i
      show toReal (Fin.append us ps i) = v i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [hv, Fin.append_left]; rfl
      · simp only [hv, Fin.append_right]; rfl
    exact e ▸ h
  obtain ⟨hf0, hJx0, hJu0, -⟩ := NonlinearSys.dynModelFloat_deriv_mem (xs := fun _ => x₀)
    (us := fun _ => v) hDs (fun _ => hx) fun _ => hpt
  have hbox := fun y hy => NonlinearSys.dynModelFloat_deriv_mem (xs := fun _ => x₀)
    (us := fun _ => y) hD (fun _ => hx) fun _ => hy
  -- the parameter is within the radii of the box
  have hrad : ∀ k, |δ k| ≤ toReal (maximum (subUp (P.sup k) (ps k)) (subUp (ps k) (P.inf k))) := by
    intro k
    have h1 : toReal (P.inf k) ≤ p k := (hp k).1
    have h2 : p k ≤ toReal (P.sup k) := (hp k).2
    have e : δ k = p k - toReal (ps k) := rfl
    have h3 := le_max_left (toReal (subUp (P.sup k) (ps k))) (toReal (subUp (ps k) (P.inf k)))
    have h4 := le_max_right (toReal (subUp (P.sup k) (ps k))) (toReal (subUp (ps k) (P.inf k)))
    have h5 := sub_le_subUp (P.sup k) (ps k)
    have h6 := sub_le_subUp (ps k) (P.inf k)
    rw [toReal_maximum, e, abs_le]
    exact ⟨by linarith, by linarith⟩
  -- 4. the points between, one for each entry
  choose y hy hyf using fun i => hdiff (hreg (f i) (hreg0 i))
  choose z hz hzf using fun (i : Fin n) (w : Fin (n + (m + q))) =>
    hdiff (hreg ((f i).diff n w) (hreg1 i w))
  constructor
  · -- `[∂f/∂x f]`, the last column from the derivatives of `f`
    have h := aux_entrySets (radii := fun k => maximum (subUp (P.sup k) (ps k))
        (subUp (ps k) (P.inf k))) (δ := δ)
      (C := ⟨fun i => Fin.append ((fm.jacX
          X₀ V₀).inf i) fun _ : Fin 1 =>
            (fm.f X₀
              V₀).inf i,
        fun i => Fin.append ((fm.jacX
          X₀ V₀).sup i) fun _ : Fin 1 =>
            (fm.f X₀
              V₀).sup i⟩)
      -- the values at the center and the derivatives at the points between
      (C₀ := fun i => Fin.append (fun j : Fin n => ((f i).diff n j).eval x₀ v)
        fun _ : Fin 1 => (f i).eval x₀ v)
      (D₀ := fun k i => Fin.append (fun j : Fin n => (((f i).diff n j).diff n
          (n + (m + (k : ℕ)))).eval x₀ (z i (Fin.castAdd _ j)))
        fun _ : Fin 1 => ((f i).diff n (n + (m + (k : ℕ)))).eval x₀ (y i))
      (D := fun k => ⟨fun i => Fin.append (fun j => ((fm.hess X₀ Vp i).inf
              (Fin.castAdd (m + q) j) (Fin.natAdd n (Fin.natAdd m k)))) fun _ : Fin 1 =>
          (fm.jacU X₀
            Vp).inf i (Fin.natAdd m k),
        fun i => Fin.append (fun j => ((fm.hess X₀ Vp i).sup
              (Fin.castAdd (m + q) j) (Fin.natAdd n (Fin.natAdd m k)))) fun _ : Fin 1 =>
          (fm.jacU X₀
            Vp).sup i (Fin.natAdd m k)⟩)
      ?_ ?_ hrad
    · -- the matrix is the center plus the derivatives times the offsets
      simp only [L, NonlinParamSys.linearizeSetsFloat, Vector.get_ofFn]
      refine (congrArg (· ∈ _) ?_).mp h
      funext i j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
        exact (hzf i (Fin.castAdd _ j)).symm
      · simp only [Fin.append_right]
        exact (hyf i).symm
    · exact aux_join (fun i j => Real.Interval.mem_mat_iff.mp hJx0 i j) hf0
    · exact fun k => aux_join (fun i j => Real.Interval.mem_mat_iff.mp
        ((hbox _ (hz i (Fin.castAdd _ j))).2.2.2 i) (Fin.castAdd _ j)
          (Fin.natAdd n (Fin.natAdd m k)))
        fun i => Real.Interval.mem_mat_iff.mp (hbox _ (hy i)).2.2.1 i (Fin.natAdd m k)
  · -- `∂f/∂u`
    have h := aux_entrySets (radii := fun k => maximum (subUp (P.sup k) (ps k))
        (subUp (ps k) (P.inf k))) (δ := δ)
      (C := ⟨fun i j => (fm.jacU X₀
          V₀).inf i (Fin.castAdd q j),
        fun i j => (fm.jacU X₀
          V₀).sup i (Fin.castAdd q j)⟩)
      -- the values at the center and the derivatives at the points between
      (C₀ := fun i (j : Fin m) => ((f i).diff n (n + (j : ℕ))).eval x₀ v)
      (D₀ := fun k i j => (((f i).diff n (n + (j : ℕ))).diff n (n + (m + (k : ℕ)))).eval x₀
        (z i (Fin.natAdd n (Fin.castAdd q j))))
      (D := fun k => ⟨fun i j => (fm.hess
          X₀ Vp i).inf
            (Fin.natAdd n (Fin.castAdd q j)) (Fin.natAdd n (Fin.natAdd m k)),
        fun i j => (fm.hess
          X₀ Vp i).sup
            (Fin.natAdd n (Fin.castAdd q j)) (Fin.natAdd n (Fin.natAdd m k))⟩)
      ?_ ?_ hrad
    · -- the matrix is the center plus the derivatives times the offsets
      simp only [L, NonlinParamSys.linearizeSetsFloat, Vector.get_ofFn]
      refine (congrArg (· ∈ _) ?_).mp h
      funext i j
      exact (hzf i (Fin.natAdd n (Fin.castAdd q j))).symm
    · exact Real.Interval.mem_mat_iff.mpr fun i j =>
        Real.Interval.mem_mat_iff.mp hJu0 i (Fin.castAdd q j)
    · exact fun k => Real.Interval.mem_mat_iff.mpr fun i j => Real.Interval.mem_mat_iff.mp
        ((hbox _ (hz i (Fin.natAdd n (Fin.castAdd q j)))).2.2.2 i) (Fin.natAdd n (Fin.castAdd q j))
          (Fin.natAdd n (Fin.natAdd m k))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
