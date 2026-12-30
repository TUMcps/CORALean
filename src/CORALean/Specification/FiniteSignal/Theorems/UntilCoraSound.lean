module

public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.Specification.FiniteSignal.Operations.Combine
public import CORALean.Specification.FiniteSignal.Operations.UntilCora
public import CORALean.Specification.FiniteSignal.Theorems.FindIntervalsMapValue
public import CORALean.Specification.FiniteSignal.Theorems.UntilSpec
public import CORALean.Specification.FiniteSignal.Theorems.AtEqValueAt
public import CORALean.Specification.FiniteSignal.Theorems.CombineSpec
public import CORALean.Specification.FiniteSignal.Theorems.PairsOfValid
public import CORALean.Specification.FiniteSignal.Theorems.ValueAtConsOfGe

@[expose] public section

/-!
# Where the until of two finite signals is true, there is a witness

If CORA.cpp's `until(I, rhs, low, up)` of two finite signals [1], with `low` below `up`, is `up` at
the time `t`, then the right signal is at least `up` at `t` and `0` is in `I` (half-open: the left
signal is not asked there), or a run `L` of the left signal (at least `up`, `findIntervals`), a
run `R` of the right one and a witness `w` exist: `t` lies in `L`, `w` in `L` and `R`, and
`w - t` in `I`, each within the tolerance `eps`. Over `ℝ`.

## Inputs
* `V` – truth values
* `eps` – machine epsilon
* `p` – interval lower bound
* `q` – interval upper bound
* `bot` – value without a witness
* `up` – value of a witness
* `lsig` – left signal
* `rsig` – right signal

## Hypotheses
* `hb` – `bot` lies below `up`
* `hl` – the duration of the left signal is nonnegative
* `hr` – the right signal is valid
* `hd` – both signals have equal duration
* `he` – the tolerance is nonnegative
* `hpq` – the interval is not empty

## Conclusion
* a signal of the same duration with a witness at every time where it is `up`

## References

* [1] [N. Kochdumper and S. Bak. "Fully Automated Verification of Linear Time-Invariant Systems
      against Signal Temporal Logic Specifications via Reachability Analysis". Nonlinear Analysis:
      Hybrid Systems,
      2024.](../../../../../references/2024/kochdumper-nahs-stl-lti-verification.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   30-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- With exact differences, the piece of CORA.cpp is the piece of `until?` on the real values. -/
private theorem aux_piece {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋]
    (hsub : ∀ a b : 𝕋, SoundFloatArithmetic.toReal (subUp a b)
      = SoundFloatArithmetic.toReal a - SoundFloatArithmetic.toReal b)
    (hsub' : ∀ a b : 𝕋, SoundFloatArithmetic.toReal (subDown a b)
      = SoundFloatArithmetic.toReal a - SoundFloatArithmetic.toReal b)
    (eps p : 𝕋) (q : WithTop 𝕋) (L R : Real.Interval 𝕋) : -- --- CONCL ---
    (FiniteSignal.step_untilPieceCora eps p q L R).map (fun x =>
        (⟨SoundFloatArithmetic.toReal x.1, SoundFloatArithmetic.toReal x.2⟩ : Real.Interval ℝ))
      = FiniteSignal.untilPiece (SoundFloatArithmetic.toReal eps) (SoundFloatArithmetic.toReal p)
        (((q.map SoundFloatArithmetic.toReal : WithTop ℝ) : WithBot (WithTop ℝ)) : EReal)
        ⟨SoundFloatArithmetic.toReal L.inf, SoundFloatArithmetic.toReal L.sup⟩
        ⟨SoundFloatArithmetic.toReal R.inf,
          SoundFloatArithmetic.toReal R.sup⟩ := by -- --- PROOF ---
  have hmax : ∀ a b : ℝ, max (a : EReal) b = ((max a b : ℝ) : EReal) := fun a b =>
    (EReal.coe_strictMono.monotone.map_max).symm
  have hmin : ∀ a b : ℝ, min (a : EReal) b = ((min a b : ℝ) : EReal) := fun a b =>
    (EReal.coe_strictMono.monotone.map_min).symm
  have hle : ∀ a b c : ℝ, ((a : EReal) - b ≤ c) ↔ a - b ≤ c := fun a b c => by
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  have htop : ((⊤ : WithTop ℝ) : WithBot (WithTop ℝ)) = (⊤ : EReal) := rfl
  have hco : ∀ y : ℝ, (((y : WithTop ℝ) : WithBot (WithTop ℝ)) : EReal) = (y : EReal) :=
    fun _ => rfl
-- both sides as ifs of minima and maxima of the real values
  unfold FiniteSignal.step_untilPieceCora FiniteSignal.untilPiece
  cases q with
  | top =>
    simp only [le_iff_toReal_le (𝕋 := 𝕋), hsub, apply_ite (Option.map _), apply_ite Prod.fst,
      apply_ite Prod.snd, apply_ite SoundFloatArithmetic.toReal, Option.map_none, Option.map_some,
      ← max_def, ← min_def, WithTop.map_top, htop, EReal.sub_top, bot_le, max_eq_right,
      ← EReal.coe_sub, hmax, hmin, EReal.coe_le_coe_iff, EReal.toReal_coe]
  | coe y =>
    simp only [le_iff_toReal_le (𝕋 := 𝕋), hsub, hsub', apply_ite (Option.map _),
      apply_ite Prod.fst, apply_ite Prod.snd, apply_ite SoundFloatArithmetic.toReal,
      Option.map_none, Option.map_some, ← max_def, ← min_def, WithTop.map_coe, hco,
      ← EReal.coe_sub, hmax, hmin, EReal.coe_le_coe_iff, EReal.toReal_coe]

/-- A time of a piece has a witness: within `eps`, it lies in the left run, the witness in both
runs, and their distance in the interval. -/
private theorem aux_witness (eps p : ℝ) (q : WithTop ℝ) (L R : Real.Interval ℝ) (lo hi t : ℝ)
    (he : 0 ≤ eps) (hpq : ∀ y : ℝ, q = y → p ≤ y)
    (h : FiniteSignal.untilPiece eps p ((q : WithBot (WithTop ℝ)) : EReal) L R = some ⟨lo, hi⟩)
    (hlo : lo ≤ t) (hhi : t ≤ hi) : -- --- CONCL ---
    (L.inf - eps ≤ t ∧ t ≤ L.sup + eps) ∧ ∃ w, (L.inf - eps ≤ w ∧ w ≤ L.sup + eps) ∧
      (R.inf - eps ≤ w ∧ w ≤ R.sup + eps) ∧ t + p - eps ≤ w ∧
        ∀ y : ℝ, q = y → w ≤ t + y + eps := by -- --- PROOF ---
  have h1 : max L.inf R.inf - min L.sup R.sup ≤ eps := by
    by_contra h1
    simp [FiniteSignal.untilPiece, h1] at h
  -- the ends `a` and `b` of the piece before they are put in order
  obtain ⟨a, b, hab, haL, hbL, hbM, hay, hlo', hhi'⟩ : ∃ a b : ℝ, a - b ≤ eps ∧ L.inf ≤ a ∧
      b ≤ L.sup ∧ b ≤ max (max L.inf R.inf) (min L.sup R.sup) - p ∧
      (∀ y : ℝ, q = y → min (max L.inf R.inf) (min L.sup R.sup) - y ≤ a) ∧
      lo = min a b ∧ hi = max a b := by
-- minima and maxima of extended reals that are reals
    have hmax : ∀ a b : ℝ, max (a : EReal) b = ((max a b : ℝ) : EReal) := fun a b =>
      (EReal.coe_strictMono.monotone.map_max).symm
    have hmin : ∀ a b : ℝ, min (a : EReal) b = ((min a b : ℝ) : EReal) := fun a b =>
      (EReal.coe_strictMono.monotone.map_min).symm
    have htop : ((⊤ : WithTop ℝ) : WithBot (WithTop ℝ)) = (⊤ : EReal) := rfl
    have hco : ∀ y : ℝ, (((y : WithTop ℝ) : WithBot (WithTop ℝ)) : EReal) = (y : EReal) :=
      fun _ => rfl
-- the two cases of the upper bound of the interval
    unfold FiniteSignal.untilPiece at h
    rw [if_neg (not_not.mpr h1)] at h
    cases q with
    | top =>
      simp only [htop, EReal.sub_top, bot_le, max_eq_right, ← EReal.coe_sub, hmin,
        ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.toReal_coe, hmax] at h
      split_ifs at h with h2
      simp only [Option.some.injEq, Real.Interval.mk.injEq] at h
      refine ⟨L.inf, min (max (max L.inf R.inf) (min L.sup R.sup) - p) L.sup, h2, le_rfl,
        min_le_right _ _, min_le_left _ _, fun y hy => (WithTop.top_ne_coe hy).elim,
        h.1.symm, h.2.symm⟩
    | coe y =>
      simp only [hco, ← EReal.coe_sub, hmin, hmax, EReal.coe_le_coe_iff, EReal.toReal_coe] at h
      split_ifs at h with h2
      simp only [Option.some.injEq, Real.Interval.mk.injEq] at h
      refine ⟨max (min (max L.inf R.inf) (min L.sup R.sup) - y) L.inf,
        min (max (max L.inf R.inf) (min L.sup R.sup) - p) L.sup, h2, le_max_right _ _,
        min_le_right _ _, min_le_left _ _, fun y' hy => ?_, h.1.symm, h.2.symm⟩
      rw [← WithTop.coe_inj.mp hy]
      exact le_max_left _ _
  -- the time lies between the ends, up to the tolerance
  have hta : a - eps ≤ t := le_trans (le_min (by linarith) (by linarith)) (hlo' ▸ hlo)
  have htb : t ≤ b + eps := le_trans (hhi' ▸ hhi) (max_le (by linarith) (by linarith))
  -- the two bounds of `L & R`, in order or not
  have hm : max L.inf R.inf - eps ≤ min (max L.inf R.inf) (min L.sup R.sup) :=
    le_min (by linarith) (by linarith)
  have hM : max (max L.inf R.inf) (min L.sup R.sup) ≤ min L.sup R.sup + eps :=
    max_le (by linarith) (by linarith)
  have hw : max (min (max L.inf R.inf) (min L.sup R.sup)) (t + p - eps)
      ≤ max (max L.inf R.inf) (min L.sup R.sup) :=
    max_le min_le_max (by linarith)
  have hw' := hm.trans (le_max_left _ (t + p - eps))
  refine ⟨⟨by linarith, by linarith⟩, max (min (max L.inf R.inf) (min L.sup R.sup)) (t + p - eps),
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, le_max_right _ _, fun y hy => max_le ?_ ?_⟩
  · linarith [le_max_left L.inf R.inf]
  · linarith [min_le_left L.sup R.sup]
  · linarith [le_max_right L.inf R.inf]
  · linarith [min_le_right L.sup R.sup]
  · linarith [hay y hy]
  · linarith [hpq y hy]
/-- The two orders of real time stamps, the float layer's and the real one, are one. -/
private theorem aux_order :
    @CORALean.Float.instTimeOrder ℝ _ _ _ = @instTimeOrderOfLinearOrder ℝ _ := by
  unfold CORALean.Float.instTimeOrder instTimeOrderOfLinearOrder
  congr 1 <;> exact Subsingleton.elim _ _

/-- Over `ℝ`, CORA.cpp's until of Boolean signals is `until?`. -/
private theorem aux_until_eq (eps p : ℝ) (q : WithTop ℝ)
    (lsig rsig : FiniteSignal ℝ Bool) : -- --- CONCL ---
    (if ¬ TimeOrder.Eqv lsig.duration rsig.duration then none
      else FiniteSignal.step_untilRunsCora eps false false true lsig p q rsig)
      = FiniteSignal.until? eps lsig p
        ((q : WithBot (WithTop ℝ)) : EReal) rsig := by -- --- PROOF ---
-- over the reals the pieces agree
  have hex : ∀ a b : ℝ, (subUp a b : ℝ) = a - b := fun _ _ => (sub_eq_add_neg _ _).symm
  have hex' : ∀ a b : ℝ, (subDown a b : ℝ) = a - b := fun _ _ => (sub_eq_add_neg _ _).symm
  have hpiece : ∀ L R : Real.Interval ℝ,
      (FiniteSignal.step_untilPieceCora eps p q L R).map
          (fun x => (⟨x.1, x.2⟩ : Real.Interval ℝ))
        = FiniteSignal.untilPiece eps p ((q : WithBot (WithTop ℝ)) : EReal) L R := by
    intro L R
    have hp := aux_piece (𝕋 := ℝ) hex hex' eps p q L R
    have hid : (SoundFloatArithmetic.toReal : ℝ → ℝ) = id := rfl
    rw [hid, WithTop.map_id] at hp
    exact hp
-- and so is the indicator of a piece
  have hind : ∀ dur lo hi : ℝ, FiniteSignal.step_indicatorCora false true dur lo hi
      = FiniteSignal.indicator? dur lo hi true := by
    intro dur lo hi
    have : (fun b : Bool => if b then true else false) = id := by
      funext b
      cases b <;> rfl
    unfold FiniteSignal.step_indicatorCora
    rw [this]
    simp
    rw [aux_order]
  have hor : (fun x y : Bool => max x y) = fun x y => x || y := by
    funext x y
    cases x <;> cases y <;> rfl
  unfold FiniteSignal.step_untilRunsCora FiniteSignal.until?
  rw [aux_order]
  have heq : TimeOrder.Eqv lsig.duration rsig.duration ↔ lsig.duration = rsig.duration := Iff.rfl
  refine if_congr (not_congr heq) rfl (congrArg _ (funext fun sig => ?_))
  -- the loops over the pairs of runs agree step by step
  refine congrArg (fun f => List.foldlM f sig _) (funext fun sig => funext fun LR => ?_)
  -- the step of `until?`, written out
  change _ = (match FiniteSignal.untilPiece eps p ((q : WithBot (WithTop ℝ)) : EReal) LR.1 LR.2 with
    | none => some sig
    | some ⟨lo, hi⟩ =>
      if lo < hi then
        (FiniteSignal.indicator? lsig.duration lo hi true).bind fun ind =>
          FiniteSignal.combine? (fun x y => x || y) [sig, ind]
      else some sig)
  rw [← hpiece LR.1 LR.2]
  cases FiniteSignal.step_untilPieceCora eps p q LR.1 LR.2 with
  | none => rfl
  | some x =>
    simp only [Option.map_some, hind, hor]


/-- The statement for Boolean signals. -/
private theorem aux_sound (eps p : ℝ) (q : WithTop ℝ)
    (lsig rsig : FiniteSignal ℝ Bool) (hl : 0 ≤ lsig.duration) (hd : lsig.duration = rsig.duration)
    (he : 0 ≤ eps) (hpq : ∀ y : ℝ, q = y → p ≤ y) : -- --- CONCL ---
    ∃ r, FiniteSignal.step_untilRunsCora eps false false true lsig p q rsig = some r ∧
      r.IsValid ∧ r.duration = lsig.duration ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ lsig.duration → r.at? t = some true →
        ∃ L ∈ lsig.findIntervals (fun v => decide (true ≤ v)),
          ∃ R ∈ rsig.findIntervals (fun v => decide (true ≤ v)),
            (L.inf - eps ≤ t ∧ t ≤ L.sup + eps) ∧ ∃ w, (L.inf - eps ≤ w ∧ w ≤ L.sup + eps) ∧
              (R.inf - eps ≤ w ∧ w ≤ R.sup + eps) ∧ t + p - eps ≤ w ∧
                ∀ y : ℝ, q = y → w ≤ t + y + eps := by -- --- PROOF ---
  -- the computation is `until?`, whose values `until?_spec` states
  obtain ⟨r, hr, hv, hdur, hval⟩ :=
    FiniteSignal.until?_spec eps lsig rsig p ((q : WithBot (WithTop ℝ)) : EReal) hl hd
  have hrun := (aux_until_eq eps p q lsig rsig).trans hr
  rw [if_neg (not_not.mpr (show TimeOrder.Eqv lsig.duration rsig.duration from hd))] at hrun
  refine ⟨r, hrun, hv, hdur, fun t ht0 ht1 htrue => ?_⟩
  -- a true value lies in the piece of a pair of runs
  obtain ⟨L, hL, R, hR, lo, hi, hp, -, -, -, hlo, hhi⟩ := (hval t ht0 ht1).mp htrue
  have hthi : t ≤ hi := hhi.elim le_of_lt fun h => ht1.trans h
  exact ⟨L, hL, R, hR, aux_witness eps p q L R lo hi t he hpq hp hlo hthi⟩

/-- An injective map of the values that commutes with the operation commutes with `combine`. -/
private theorem aux_combine_map {T V W : Type} [TimeOrder T] [Zero T] [DecidableEq V]
    [DecidableEq W] (g : V → W) (op : V → V → V) (op' : W → W → W) (a b : FiniteSignal T V)
    (hg : Function.Injective g) (hop : ∀ x y, op' (g x) (g y) = g (op x y)) : -- --- CONCL ---
    FiniteSignal.combine? op' [(⟨a.time, a.value.map g⟩ : FiniteSignal T W),
        ⟨b.time, b.value.map g⟩]
      = (FiniteSignal.combine? op [a, b]).map
          fun s => ⟨s.time, s.value.map g⟩ := by -- --- PROOF ---
  -- one step of the loop commutes with the map
  have hemit : ∀ (t : T) (v : V) (ls rs : List (T × V)) (rest : List (T × V)),
      FiniteSignal.combineEmit op' t (g v) (ls.map (Prod.map id g)) (rs.map (Prod.map id g))
          (rest.map (Prod.map id g))
        = (FiniteSignal.combineEmit op t v ls rs rest).map (Prod.map id g) := by
    intro t v ls rs rest
    cases ls with
    | nil => rfl
    | cons l ls =>
      cases rs with
      | nil => rfl
      | cons r rs =>
        simp only [List.map_cons, FiniteSignal.combineEmit, Prod.map_snd, hop, hg.ne_iff]
        split_ifs <;> rfl
  -- and so does the loop
  have hloop : ∀ (L R : List (T × V)),
      FiniteSignal.combineLoop op' (L.map (Prod.map id g)) (R.map (Prod.map id g))
        = (FiniteSignal.combineLoop op L R).map (Prod.map id g) := by
    intro L R
-- the cases of the loop: the left, both or the right signal advance
    induction L, R using FiniteSignal.combineLoop.induct with
    | case1 l ls r rs hlt ih =>
      have := hemit l.1 (op l.2 r.2) ls (r :: rs) (FiniteSignal.combineLoop op ls (r :: rs))
      simp only [List.map_cons] at this ih ⊢
      simp only [FiniteSignal.combineLoop, Prod.map_fst, Prod.map_snd, id_eq, hlt, if_true,
        hop, ih]
      exact this
    | case2 l ls r rs hlt heq ih =>
      have := hemit l.1 (op l.2 r.2) ls rs (FiniteSignal.combineLoop op ls rs)
      simp only [List.map_cons, FiniteSignal.combineLoop, Prod.map_fst, Prod.map_snd, id_eq, hlt,
        heq, if_true, if_false, hop, ih]
      exact this
    -- the right signal advances
    | case3 l ls r rs hlt heq ih =>
      have := hemit r.1 (op l.2 r.2) (l :: ls) rs (FiniteSignal.combineLoop op (l :: ls) rs)
      simp only [List.map_cons] at this ih ⊢
      simp only [FiniteSignal.combineLoop, Prod.map_fst, Prod.map_snd, id_eq, hlt, heq, if_false,
        hop, ih]
      exact this
    | case4 L R h =>
      cases L with
      | nil => simp [FiniteSignal.combineLoop]
      | cons l ls =>
        cases R with
        | nil => simp [FiniteSignal.combineLoop]
        | cons r rs => exact absurd rfl (h l ls r rs rfl)
  have hpairs : ∀ s : FiniteSignal T V,
      FiniteSignal.pairs (⟨s.time, s.value.map g⟩ : FiniteSignal T W)
        = s.pairs.map (Prod.map id g) := fun s => by
    simp [FiniteSignal.pairs, List.zip_map_right]
  -- the constructor's checks hold of the mapped values as of the values
  have hmk : ∀ (time : List T) (value : List V), FiniteSignal.mk? time (value.map g)
      = (FiniteSignal.mk? time value).map fun s => ⟨s.time, s.value.map g⟩ := by
    intro time value
    have hchain : (value.map g).IsChain (· ≠ ·) ↔ value.IsChain (· ≠ ·) := by
      rw [List.isChain_map]
      simp only [hg.ne_iff]
    unfold FiniteSignal.mk?
    simp only [List.length_map, hchain]
    split_ifs <;> rfl
  have hfst : ∀ L : List (T × V), (L.map (Prod.map id g)).map Prod.fst = L.map Prod.fst :=
    fun L => by simp [Function.comp_def]
  have hsnd : ∀ L : List (T × V), (L.map (Prod.map id g)).map Prod.snd
      = (L.map Prod.snd).map g := fun L => by simp [Function.comp_def]
  simp only [FiniteSignal.combine?, hpairs, hloop, hfst, hsnd, hmk]

/-- The until over a totally ordered type of truth values, with `low` the least one, is the
Boolean until of the signals thresholded at `up`. -/
private theorem aux_threshold {V : Type} [LinearOrder V] (eps p : ℝ) (q : WithTop ℝ) (bot up : V)
    (hb : bot < up) (lsig rsig : FiniteSignal ℝ V) : -- --- CONCL ---
    FiniteSignal.step_untilRunsCora eps bot bot up lsig p q rsig
      = (FiniteSignal.step_untilRunsCora eps false false true
          ⟨lsig.time, lsig.value.map fun v => decide (up ≤ v)⟩ p q
          ⟨rsig.time, rsig.value.map fun v => decide (up ≤ v)⟩).map
            fun s => ⟨s.time, s.value.map fun b => if b then up else bot⟩ := by -- --- PROOF ---
  have hg : Function.Injective fun b : Bool => if b then up else bot := by
    intro x y h
    cases x <;> cases y <;> simp_all [hb.ne, hb.ne']
  -- the runs of the thresholded signals are the runs at least `up`
  have hruns : ∀ s : FiniteSignal ℝ V,
      FiniteSignal.findIntervals
          (⟨s.time, s.value.map fun v => decide (up ≤ v)⟩ : FiniteSignal ℝ Bool)
          (fun v => decide (true ≤ v))
        = s.findIntervals (fun v => decide (up ≤ v)) := fun s => by
    rw [FiniteSignal.findIntervals_map]
    congr 1
    funext v
    cases decide (up ≤ v) <;> rfl
  -- the start signal and the indicator are the mapped Boolean ones
  have hmk : ∀ d : ℝ, FiniteSignal.mk? [d] [bot]
      = (FiniteSignal.mk? [d] [false]).map
          fun s => ⟨s.time, s.value.map fun b => if b then up else bot⟩ := fun d => by
    unfold FiniteSignal.mk?
    simp only [List.length_cons, List.length_nil, List.isChain_singleton]
    split_ifs <;> rfl
  have hind : ∀ dur lo hi : ℝ, FiniteSignal.step_indicatorCora bot up dur lo hi
      = (FiniteSignal.step_indicatorCora false true dur lo hi).map
          fun s => ⟨s.time, s.value.map fun b => if b then up else bot⟩ := fun dur lo hi => by
    have h1 : decide (up ≠ bot) = true := decide_eq_true hb.ne'
    have h2 : decide ((true : Bool) ≠ false) = true := rfl
    unfold FiniteSignal.step_indicatorCora
    rw [h1, h2, Option.map_map]
    congr 1
    funext s
    simp only [Function.comp_apply, List.map_map]
    congr 2
    funext b
    cases b <;> rfl
  -- and so is the maximum of two signals
  have hmax : ∀ a b : FiniteSignal ℝ Bool,
      FiniteSignal.combine? (fun x y => max x y)
          [(⟨a.time, a.value.map fun b => if b then up else bot⟩ : FiniteSignal ℝ V),
            ⟨b.time, b.value.map fun b => if b then up else bot⟩]
        = (FiniteSignal.combine? (fun x y => max x y) [a, b]).map
            fun s => ⟨s.time, s.value.map fun b => if b then up else bot⟩ := fun a b => by
    refine aux_combine_map _ _ _ a b hg fun x y => ?_
    cases x <;> cases y <;> simp [hb.le]
  -- hence the loop over the pairs of runs commutes with the map
  unfold FiniteSignal.step_untilRunsCora
  rw [aux_order]
  have hdl : (⟨lsig.time, lsig.value.map fun v => decide (up ≤ v)⟩ : FiniteSignal ℝ Bool).duration
      = lsig.duration := rfl
  have hdr : (⟨rsig.time, rsig.value.map fun v => decide (up ≤ v)⟩ : FiniteSignal ℝ Bool).duration
      = rsig.duration := rfl
  rw [hdl]
  dsimp only
  rw [hruns, hruns, hmk, Option.bind_map, Option.map_bind]
  refine congrArg _ (funext fun sig => ?_)
  simp only [Function.comp_apply]
  generalize (List.flatMap _ _) = pairs
-- each pair of runs adds the mapped piece
  induction pairs generalizing sig with
  | nil => rfl
  | cons LR rest ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    cases FiniteSignal.step_untilPieceCora eps p q LR.1 LR.2 with
    | none => exact ih sig
    -- a piece of positive length adds its indicator
    | some x =>
      by_cases hlt : x.1 < x.2
      swap
      · simp only [hlt, if_false]
        exact ih sig
      simp only [hlt, if_true, hind]
      cases FiniteSignal.step_indicatorCora false true lsig.duration x.1 x.2 with
      | none => rfl
      | some ind =>
        simp only [Option.map_some, Option.bind_some, hmax]
        cases FiniteSignal.combine? (fun x y => max x y) [sig, ind] with
        | none => rfl
        | some next =>
          have h := ih next
          simp only [hind] at h
          exact h


/-- A nonempty list of breakpoints holds a value everywhere. -/
private theorem aux_valueAt_isSome {T V : Type} [LinearOrder T] : ∀ (L : List (T × V)) (t : T),
    L ≠ [] → ∃ v, FiniteSignal.valueAt L t = some v
  | [], _, h => absurd rfl h
  | [p], t, _ => ⟨p.2, FiniteSignal.valueAt_singleton p t⟩
  | p :: x :: rest, t, _ => by
    by_cases ht : t < p.1
    · exact ⟨p.2, FiniteSignal.valueAt_cons_of_lt p _ t ht⟩
    · rw [FiniteSignal.valueAt_cons_of_ge p _ t ht (by simp)]
      exact aux_valueAt_isSome (x :: rest) t (by simp)

/-- The statement for the pieces of the pairs of runs over any truth values. -/
private theorem aux_runs {V : Type} [LinearOrder V] (eps p : ℝ) (q : WithTop ℝ)
    (bot up : V) (hb : bot < up) (lsig rsig : FiniteSignal ℝ V) (hl : 0 ≤ lsig.duration)
    (hd : lsig.duration = rsig.duration) (he : 0 ≤ eps)
    (hpq : ∀ y : ℝ, q = y → p ≤ y) : -- --- CONCL ---
    ∃ r, FiniteSignal.step_untilRunsCora eps bot bot up lsig p q rsig = some r ∧ r.IsValid ∧
      r.duration = lsig.duration ∧ ∀ t : ℝ, 0 ≤ t → t ≤ lsig.duration → r.at? t = some up →
        ∃ L ∈ lsig.findIntervals (fun v => decide (up ≤ v)),
          ∃ R ∈ rsig.findIntervals (fun v => decide (up ≤ v)),
            (L.inf - eps ≤ t ∧ t ≤ L.sup + eps) ∧ ∃ w, (L.inf - eps ≤ w ∧ w ≤ L.sup + eps) ∧
              (R.inf - eps ≤ w ∧ w ≤ R.sup + eps) ∧ t + p - eps ≤ w ∧
                ∀ y : ℝ, q = y → w ≤ t + y + eps := by -- --- PROOF ---
  -- the Boolean until of the thresholded signals, mapped back
  obtain ⟨r, hr, hv, hdur, hval⟩ := aux_sound eps p q
    ⟨lsig.time, lsig.value.map fun v => decide (up ≤ v)⟩
    ⟨rsig.time, rsig.value.map fun v => decide (up ≤ v)⟩ hl hd he hpq
  have hg : Function.Injective fun b : Bool => if b then up else bot := by
    intro x y h
    cases x <;> cases y <;> simp_all [hb.ne, hb.ne']
  -- mapping the values keeps a signal valid
  have hvm : (⟨r.time, r.value.map fun b => if b then up else bot⟩ : FiniteSignal ℝ V).IsValid := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    refine ⟨h1, by simpa using h2, h3, ?_, h5⟩
    change (r.value.map _).IsChain (· ≠ ·)
    rw [List.isChain_map]
    simpa only [hg.ne_iff] using h4
  refine ⟨⟨r.time, r.value.map fun b => if b then up else bot⟩, ?_, hvm, hdur,
    fun t ht0 ht1 hup => ?_⟩
  · rw [aux_threshold eps p q bot up hb, hr]
    rfl
  -- the value `up` is the image of `true` only
  have hat : r.at? t = some true := by
    have hmap : (⟨r.time, r.value.map fun b => if b then up else bot⟩ : FiniteSignal ℝ V).at? t
        = (r.at? t).map fun b => if b then up else bot := by
      unfold FiniteSignal.at?
      change (if 0 ≤ t ∧ t ≤ r.duration then (r.value.map _)[_]? else none) = _
      split_ifs <;> simp only [List.getElem?_map, Option.map_none]
      rfl
    rw [hmap, Option.map_eq_some_iff] at hup
    obtain ⟨b, hv, hb'⟩ := hup
    cases b
    · exact absurd hb' hb.ne
    · exact hv
-- the runs of the thresholded signals are the runs at least `up`
  obtain ⟨L, hL, R, hR, h⟩ := hval t ht0 ht1 hat
  have hruns : ∀ s : FiniteSignal ℝ V,
      FiniteSignal.findIntervals
          (⟨s.time, s.value.map fun v => decide (up ≤ v)⟩ : FiniteSignal ℝ Bool)
          (fun v => decide (true ≤ v))
        = s.findIntervals (fun v => decide (up ≤ v)) := fun s => by
    rw [FiniteSignal.findIntervals_map]
    congr 1
    funext v
    cases decide (up ≤ v) <;> rfl
  exact ⟨L, hruns lsig ▸ hL, R, hruns rsig ▸ hR, h⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- Where CORA.cpp's until of two finite signals is `up`, there is a witness: a run of each signal
with a time in the interval, each within the tolerance, or, for an interval from `0`, the right
signal is at least `up` at that very time. -/
theorem FiniteSignal.untilCora?_sound {V : Type} [LinearOrder V] (eps p : ℝ) (q : WithTop ℝ)
    (bot up : V) (hb : bot < up) (lsig rsig : FiniteSignal ℝ V) (hl : 0 ≤ lsig.duration)
    (hr : rsig.IsValid) (hd : lsig.duration = rsig.duration) (he : 0 ≤ eps)
    (hpq : ∀ y : ℝ, q = y → p ≤ y) : -- --- CONCL ---
    ∃ r, FiniteSignal.untilCora? eps bot bot up lsig p q rsig = some r ∧
      r.duration = lsig.duration ∧ ∀ t : ℝ, 0 ≤ t → t ≤ lsig.duration → r.at? t = some up →
        (∃ L ∈ lsig.findIntervals (fun v => decide (up ≤ v)),
          ∃ R ∈ rsig.findIntervals (fun v => decide (up ≤ v)),
            (L.inf - eps ≤ t ∧ t ≤ L.sup + eps) ∧ ∃ w, (L.inf - eps ≤ w ∧ w ≤ L.sup + eps) ∧
              (R.inf - eps ≤ w ∧ w ≤ R.sup + eps) ∧ t + p - eps ≤ w ∧
                ∀ y : ℝ, q = y → w ≤ t + y + eps)
          ∨ (p ≤ 0 ∧ ∃ v, rsig.at? t = some v ∧ up ≤ v) := by -- --- PROOF ---
  obtain ⟨s, hs, hsv, hsd, hval⟩ := aux_runs eps p q bot up hb lsig rsig hl hd he hpq
  unfold FiniteSignal.untilCora?
  rw [aux_order]
  have hc : TimeOrder.Eqv lsig.duration rsig.duration := hd
  rw [if_neg (not_not.mpr hc), hs, Option.bind_some]
  by_cases hp : ExactLe.le p zero = true
  swap
  · rw [if_neg hp]
    exact ⟨s, rfl, hsd, fun t ht0 ht1 hup => Or.inl (hval t ht0 ht1 hup)⟩
  rw [if_pos hp]
  -- the right signal is added where it is at least `up`
  obtain ⟨r, hr1, -, hr3, hr4⟩ :=
    FiniteSignal.combine?_spec (fun x y => if up ≤ y then max x up else x) s rsig hsv hr
  have hdur : r.duration = lsig.duration := by rw [hr3, hsd, ← hd, min_self]
  refine ⟨r, hr1, hdur, fun t ht0 ht1 hup => ?_⟩
  -- both signals have a value at `t`
  have hex : ∀ u : FiniteSignal ℝ V, u.IsValid → u.duration = lsig.duration →
      ∃ v, u.at? t = some v := fun u hu hud => by
    obtain ⟨b, v, rest, hq, -, -, -⟩ := FiniteSignal.pairs_of_valid u hu
    rw [FiniteSignal.at?_eq_valueAt u hu.2.1 t, if_pos ⟨ht0, hud ▸ ht1⟩, hq]
    exact aux_valueAt_isSome _ t (by simp)
  obtain ⟨x, hx⟩ := hex s hsv hsd
  obtain ⟨y, hy⟩ := hex rsig hr hd.symm
  have hok : t < s.duration ∧ t < rsig.duration ∨
      s.duration = rsig.duration ∧ t = s.duration := by
    rcases ht1.lt_or_eq with h | h
    · exact Or.inl ⟨hsd ▸ h, hd ▸ h⟩
    · exact Or.inr ⟨hsd.trans hd, hsd ▸ h⟩
  rw [hr4 t x y hx hy hok, Option.some.injEq] at hup
  split_ifs at hup with hy'
  · exact Or.inr ⟨(ExactLe.le_iff p zero).mp hp, y, hy, hy'⟩
  · exact Or.inl (hval t ht0 ht1 (hup ▸ hx))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
