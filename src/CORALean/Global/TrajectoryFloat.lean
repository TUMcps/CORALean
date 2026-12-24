module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.RatUp
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's trajectories: time points, points, data points, resampling and joining, in its order

CORA.cpp's `Trajectory` (`dynamics/trajectory/`) holds the inputs `u` (M, K, m), the states `x`
and outputs `y` (M, S, K, n) and the time points `t`. The constructor's time points are the given
ones or `i · Δt`, its sampling time the given one or the mean step `(t_K - t_1) / (K - 1)`, and it
is constant if every step is within `1e-6` of it. `dataPointsFloat` takes the finite differences
(forward, central, backward) and `uniformTimeStepFloat` interpolates linearly to `0, Δt, 2Δt, …`,
both by the host product: per entry the terms from the last to the first, `a b + s` from zero.
`concatFloat` pads the shorter parts with NaN. The rest only moves entries.

## Inputs
* `t` – the given time points (possibly none)
* `K` – the number of time points
* `timeStep` – the given sampling time, if any

## Output
* the values of each operation as CORA.cpp computes them, or the error it raises
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋]

/-- A matrix as its rows. -/
abbrev TrajMat (𝕋 : Type) := Array (Array 𝕋)

/-- A trajectory of CORA.cpp: the arrays (each optional), the time points, the sampling time,
whether the steps are constant, and the counts of trajectories, realizations and time points. -/
structure TrajectoryData (𝕋 : Type) where
  /-- The inputs (M, K or K - 1, m). -/
  u : Option (Array (TrajMat 𝕋))
  /-- The states (M, S, K or 1, n). -/
  x : Option (Array (Array (TrajMat 𝕋)))
  /-- The outputs (M, S, K, p). -/
  y : Option (Array (Array (TrajMat 𝕋)))
  /-- The time points. -/
  t : Array 𝕋
  /-- The sampling time. -/
  timeStep : 𝕋
  /-- Whether every step is the sampling time. -/
  constant : Bool
  /-- The number of trajectories. -/
  M : ℕ
  /-- The number of realizations. -/
  S : ℕ
  /-- The number of time points. -/
  K : ℕ

namespace TrajectoryFloat


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The natural number `i` as a scalar, exact below `2^53`. -/
@[step_of trajectoryTimesFloat]
def step_nat (i : ℕ) : 𝕋 := ratUp (i : ℚ)

/-- `std::abs`. -/
@[step_of trajectoryTimesFloat]
def step_abs (x : 𝕋) : 𝕋 := if le zero x then x else FloatOps.neg x

/-- `a - b`. -/
@[step_of trajectoryTimesFloat]
def step_sub (a b : 𝕋) : 𝕋 := addUp a (FloatOps.neg b)

/-- `numerics::kSamplingMatch`, `1e-6`. -/
@[step_of trajectoryTimesFloat]
def step_match : 𝕋 := ratUp ((1 : ℚ) / 10 ^ 6)

/-- The host product of two matrices: per entry the terms from the last to the first, each
`a b + s`, from zero. -/
@[step_of trajectoryTimesFloat]
def step_matmul (A B : TrajMat 𝕋) : TrajMat 𝕋 :=
  let k := (A.getD 0 #[]).size
  let m := (B.getD 0 #[]).size
  A.map fun row => (List.range m).toArray.map fun j =>
    (List.range k).foldr (fun q s => addUp (mulUp (row.getD q zero) ((B.getD q #[]).getD j zero)) s)
      zero

/-- A dense matrix of `rows × cols` zeros with the entries `(i, j, v)` added in order. -/
@[step_of trajectoryTimesFloat]
def step_accumulate (rows cols : ℕ) (entries : List (ℕ × ℕ × 𝕋)) : TrajMat 𝕋 :=
  entries.foldl (fun D (i, j, v) =>
      D.modify i fun row => row.modify j fun a => addUp a v)
    (Array.replicate rows (Array.replicate cols zero))

/-- The first `n` rows of a matrix. -/
@[step_of trajectoryTimesFloat]
def step_take (A : TrajMat 𝕋) (n : ℕ) : TrajMat 𝕋 := A.extract 0 n

/-- The number of naturals `i ≥ start` with `i ≤ y`, counting up (at most `fuel` of them). -/
@[step_of trajectoryTimesFloat]
def step_count (y : 𝕋) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | fuel + 1 => if le (step_nat start) y then step_count y (start + 1) fuel else start

/-- The rows of all matrices one after the other: (M, K, n) as (M K, n). -/
@[step_of trajectoryTimesFloat]
def step_flatten (As : Array (TrajMat 𝕋)) : TrajMat 𝕋 := As.foldl (· ++ ·) #[]

/-- `aux_join`: one kind of array of the parts joined: every part needs it if one has it, each
padded (by `pad`) to the time points the longest has more, arrays of one time point kept. -/
@[step_of trajectoryTimesFloat]
def step_join {α : Type} (parts : Array (TrajectoryData 𝕋)) (K : ℕ)
    (get : TrajectoryData 𝕋 → Option (Array α)) (len : Array α → ℕ) (pad : ℕ → α → α)
    (what : String) : Except String (Option (Array α)) := do
  if !parts.any (fun T => (get T).isSome) then return none
  let arrays ← parts.mapM fun T => match get T with
    | some a => pure (a, T.K)
    | none => throw s!"every part needs {what} if one has it"
  let haves := arrays.map fun (a, _) => len a
  let length := if haves.all (· == 1) then 1 else
    (arrays.zip haves).foldl (fun l ((_, k), h) => max l (h + K - k)) 0
  pure (some (arrays.foldl (fun acc (a, _) => acc ++ a.map (pad length)) #[]))

end TrajectoryFloat

open TrajectoryFloat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `aux_times`: the given time points, or `K` of them, `i · Δt`, from the sampling time. -/
def trajectoryTimesFloat (t : Array 𝕋) (K : ℕ) (timeStep : Option 𝕋) : Array 𝕋 :=
  match t.isEmpty, timeStep with
  | true, some dt => (List.range K).toArray.map fun i => mulUp (step_nat i) dt
  | _, _ => t

/-- `aux_sampling_time`: the given one, else the mean step `(t_K - t_1) / (K - 1)`, `0` for fewer
than two time points. -/
def trajectorySamplingTimeFloat (t : Array 𝕋) (timeStep : Option 𝕋) : 𝕋 :=
  match timeStep with
  | some dt => dt
  | none =>
    if t.size > 1 then divUp (step_sub (t.getD (t.size - 1) zero) (t.getD 0 zero))
      (step_nat (t.size - 1))
    else zero

/-- `aux_is_constant`: every step within `1e-6` of the sampling time, `t_i - t_{i-1} - Δt`. -/
def trajectoryIsConstantFloat (t : Array 𝕋) (dt : 𝕋) : Bool :=
  (List.range t.size).all fun i =>
    let step := step_sub (t.getD i zero) (t.getD (i - 1) zero)
    i == 0 || le (step_abs (step_sub step dt)) step_match

/-- CORA.cpp's checks of the time points and the initial states: a given sampling time within
`1e-6` of the mean step, nonnegative increasing time points, one initial state per trajectory. -/
def trajectoryCheckFloat (x : Option (Array (Array (TrajMat 𝕋)))) (t : Array 𝕋)
    (timeStep : Option 𝕋) : Except String Unit := do
  -- 1. the sampling time against the mean step
  match timeStep with
  | some dt =>
    if t.size > 1 && !le (step_abs (step_sub dt (trajectorySamplingTimeFloat t none))) step_match
    then throw "time points and average sampling time do not match"
  | none => pure ()
  -- 2. the realizations of a trajectory start from one state: the largest spread below 1e-6
  if let some xs := x then
    let spread := xs.foldl (fun s xm => xm.foldl (fun s xr =>
      (List.range ((xr.getD 0 #[]).size)).foldl (fun s i =>
        let d := step_abs (step_sub ((xr.getD 0 #[]).getD i zero)
          (((xm.getD 0 #[]).getD 0 #[]).getD i zero))
        if ltStrict s d then d else s) s) s) zero
    if !ltStrict spread step_match then throw "the realizations must share the initial state"
  -- 3. the time points
  if !(List.range t.size).all (fun i =>
      le zero (t.getD i zero) && (i == 0 || le (t.getD (i - 1) zero) (t.getD i zero))) then
    throw "t must be nonnegative and increasing"

/-- The constructor: the counts, the time points, the sampling time and whether it is constant. -/
def trajectoryMakeFloat (u : Option (Array (TrajMat 𝕋))) (x y : Option (Array (Array (TrajMat 𝕋))))
    (t : Array 𝕋) (timeStep : Option 𝕋) : Except String (TrajectoryData 𝕋) := do
  -- 1. the counts of the arrays given
  let M := [u.map (·.size), x.map (·.size), y.map (·.size)].foldl (fun a b => max a (b.getD 0)) 0
  let S := max 1 ([x, y].foldl (fun a b => max a ((b.bind (·[0]?)).map (·.size) |>.getD 0)) 0)
  let Ku := (u.bind (·[0]?)).map (·.size) |>.getD 0
  let K := max t.size ([x, y].foldl (fun a b =>
    max a ((b.bind (·[0]?) |>.bind (·[0]?)).map (·.size) |>.getD 0)) Ku)
  -- 2. the checks, the time points, the sampling time
  let times := trajectoryTimesFloat t K timeStep
  trajectoryCheckFloat x times timeStep
  let dt := trajectorySamplingTimeFloat times timeStep
  pure { u, x, y, t := times, timeStep := dt, constant := trajectoryIsConstantFloat times dt,
         M, S, K }

/-- `from_points`: the points (M, n) of every time point as the states (M, 1, K, n). -/
def trajectoryFromPointsFloat (points : Array (TrajMat 𝕋)) : Array (Array (TrajMat 𝕋)) :=
  let M := (points.getD 0 #[]).size
  (List.range M).toArray.map fun m => #[points.map fun P => P.getD m #[]]

/-- `points_at`: the states (or outputs) of the first realization of every trajectory at `k`. -/
def trajectoryPointsAtFloat (a : Array (Array (TrajMat 𝕋))) (k : ℕ) : TrajMat 𝕋 :=
  a.map fun am => ((am.getD 0 #[]).getD k #[])

/-- `initial_state`: the first state of the first realization of every trajectory. -/
def trajectoryInitialStateFloat (x : Array (Array (TrajMat 𝕋))) : TrajMat 𝕋 :=
  trajectoryPointsAtFloat x 0

/-- `aux_differences`: the weights of the finite differences, row `i` `±1 / (t_hi - t_lo)` at
`hi` and `lo` (forward at the first point, backward at the last, central between). -/
def trajectoryDifferencesFloat (t : Array 𝕋) : TrajMat 𝕋 :=
  let K := t.size
  step_accumulate K K ((List.range K).flatMap fun i =>
    let lo := if i == 0 then 0 else i - 1
    let hi := if i + 1 == K then i else i + 1
    let r := divUp one (step_sub (t.getD hi zero) (t.getD lo zero))
    [(i, hi, r), (i, lo, FloatOps.neg r)])

/-- `data_points`: per trajectory the states but the last, their successors, the derivatives
`D x` but the last (if asked) and the inputs but the last, as (M (K - 1), ·). -/
def trajectoryDataPointsFloat (T : TrajectoryData 𝕋) (derivatives : Bool) :
    Except String (TrajMat 𝕋 × TrajMat 𝕋 × Option (TrajMat 𝕋) × Option (TrajMat 𝕋)) := do
  let some x := T.x | throw "needs the states at two or more time points"
  if !(T.K ≥ 2 && ((x.getD 0 #[]).getD 0 #[]).size == T.K) then
    throw "needs the states at two or more time points"
  if T.S != 1 then throw "unsupported: trajectories with more than one realization (n_s > 1)"
  -- the states of the one realization, (M, K, n)
  let xs := x.map (·.getD 0 #[])
  let D := trajectoryDifferencesFloat T.t
  let dx := if derivatives then some (step_flatten (xs.map fun X => step_take (step_matmul D X)
    (T.K - 1))) else none
  pure (step_flatten (xs.map (step_take · (T.K - 1))), step_flatten (xs.map (·.extract 1 T.K)), dx,
    T.u.map fun u => step_flatten (u.map (step_take · (T.K - 1))))

/-- `aux_weights`: per new time point `q` the segment `[t_i, t_{i+1}]` holding it (the first or last
beyond the ends), `s = (q - t_i) / (t_{i+1} - t_i)` (`0` for an empty segment), `1 - s` at `i` and
`s` at `i + 1`. -/
def trajectoryWeightsFloat (t q : Array 𝕋) : TrajMat 𝕋 :=
  let K := t.size
  step_accumulate q.size K ((List.range q.size).flatMap fun r =>
    let qr := q.getD r zero
    -- `upper_bound`: the first time point above q, clamped to 1..K-1, minus one
    let ub := (List.range K).find? (fun j => ltStrict qr (t.getD j zero)) |>.getD K
    let i := (min (max ub 1) (K - 1)) - 1
    let span := step_sub (t.getD (i + 1) zero) (t.getD i zero)
    let s := if ltStrict zero span then divUp (step_sub qr (t.getD i zero)) span else zero
    [(r, i, step_sub one s), (r, i + 1, s)])

/-- `uniform_time_step`: kept if every step is within eps of `Δt`; else the grid `i · Δt` for
`i ≤ ⌊t_K / Δt⌋`, the arrays interpolated by the weights (inputs of `K - 1` points repeat the
last), states of one time point kept. -/
def trajectoryUniformFloat (T : TrajectoryData 𝕋) (timeStep : Option 𝕋) :
    Except String (TrajectoryData 𝕋) := do
  let dt := timeStep.getD T.timeStep
  if T.t.size < 2 then throw "needs at least two time points"
  if !(ltStrict zero dt && ltStrict dt (divUp one zero)) then
    throw "the time step must be positive"
  -- 1. a trajectory of uniform steps is kept
  let eps : 𝕋 := ratUp ((1 : ℚ) / 2 ^ 52)
  if (List.range T.t.size).all (fun i => i == 0 || ltStrict
      (step_abs (step_sub (step_sub (T.t.getD i zero) (T.t.getD (i - 1) zero)) dt)) eps) then
    return T
  -- 2. the grid: the integers i with i ≤ t_K / Δt
  let ratio := divUp (T.t.getD (T.t.size - 1) zero) dt
  let count := step_count ratio 0 (2 ^ 31)
  let q := (List.range count).toArray.map fun i => mulUp (step_nat i) dt
  -- 3. the weights and the arrays resampled
  let W := trajectoryWeightsFloat T.t q
  let u := T.u.map fun u => u.map fun U =>
    step_matmul W (if U.size < T.K then U.push (U.getD (T.K - 2) #[]) else U)
  let x := T.x.map fun x => if ((x.getD 0 #[]).getD 0 #[]).size == 1 then x
    else x.map (·.map (step_matmul W ·))
  let y := T.y.map fun y => y.map (·.map (step_matmul W ·))
  trajectoryMakeFloat u x y q (some dt)

/-- `concat`: the parts joined along the trajectories, each array padded with NaN by the time
points its part lacks to the longest; the longest part's times and sampling time. -/
def trajectoryConcatFloat (parts : Array (TrajectoryData 𝕋)) :
    Except String (TrajectoryData 𝕋) := do
  let some first := parts[0]? | throw "give at least one trajectory"
  if !parts.all (fun T => le (step_abs (step_sub T.timeStep first.timeStep)) step_match) then
    throw "the parts must share the sampling time"
  -- 1. the longest part (the first of the longest)
  let longest := parts.foldl (fun L T => if T.K > L.K then T else L) first
  let K := longest.K
  let nan : 𝕋 := divUp zero zero
  let padMat := fun (length : ℕ) (A : TrajMat 𝕋) =>
    A ++ Array.replicate (length - A.size) (Array.replicate ((A.getD 0 #[]).size) nan)
  let rows := fun (a : Array (Array (TrajMat 𝕋))) => ((a.getD 0 #[]).getD 0 #[]).size
  -- 2. each kind of array joined
  let u ← step_join parts K TrajectoryData.u (fun a => (a.getD 0 #[]).size) padMat "u"
  let x ← step_join parts K TrajectoryData.x rows (fun l a => a.map (padMat l)) "x"
  let y ← step_join parts K TrajectoryData.y rows (fun l a => a.map (padMat l)) "y"
  trajectoryMakeFloat u x y longest.t (some longest.timeStep)

/-! ## What the constructor and `from_points` guarantee -/

omit [FloatOps 𝕋] in
/-- `from_points` moves entries only: state `(m, 0, k)` is point `m` of time point `k`. -/
theorem trajectoryFromPointsFloat_exact (points : Array (TrajMat 𝕋)) : -- --- CONCL ---
    (trajectoryFromPointsFloat points).size = (points.getD 0 #[]).size ∧
      ∀ m < (points.getD 0 #[]).size, ∀ k < points.size,
        (((trajectoryFromPointsFloat points).getD m #[]).getD 0 #[]).getD k #[] =
          (points.getD k #[]).getD m #[] := by -- --- PROOF ---
  have hmap : ∀ {α β : Type} (f : α → β) (a : Array α) (i : ℕ) (d : α) (d' : β), i < a.size →
      (a.map f).getD i d' = f (a.getD i d) := fun f a i d d' hi => by simp [Array.getD, hi]
  refine ⟨by simp [trajectoryFromPointsFloat], fun m hm k hk => ?_⟩
  unfold trajectoryFromPointsFloat
  generalize (points.getD 0 #[]).size = M at hm ⊢
  -- the states of trajectory `m`: one realization, its time points
  rw [hmap _ (List.range M).toArray m 0 _ (by simpa using hm)]
  have e : (List.range M).toArray.getD m 0 = m := by simp [Array.getD, hm]
  rw [e]
  change (points.map fun P => P.getD m #[]).getD k #[] = _
  rw [hmap _ points k #[] _ hk]

omit [FloatOps 𝕋] in
/-- `points_at` moves entries only: row `m` is the state of trajectory `m`, first realization, at
`k`; on the states of `from_points` it is time point `k` as given. -/
theorem trajectoryPointsAtFloat_exact (a : Array (Array (TrajMat 𝕋))) (k : ℕ) : -- --- CONCL ---
    (trajectoryPointsAtFloat a k).size = a.size ∧
      (∀ m < a.size, (trajectoryPointsAtFloat a k).getD m #[] =
        ((a.getD m #[]).getD 0 #[]).getD k #[]) ∧
      ∀ points : Array (TrajMat 𝕋), k < points.size →
        (points.getD k #[]).size = (points.getD 0 #[]).size →
        trajectoryPointsAtFloat (trajectoryFromPointsFloat points) k =
          points.getD k #[] := by -- --- PROOF ---
  have hrow : ∀ (b : Array (Array (TrajMat 𝕋))), ∀ m < b.size,
      (trajectoryPointsAtFloat b k).getD m #[] = ((b.getD m #[]).getD 0 #[]).getD k #[] :=
    fun b m hm => by simp [trajectoryPointsAtFloat, Array.getD, hm]
  refine ⟨by simp [trajectoryPointsAtFloat], hrow a, fun points hk hsize => ?_⟩
  -- both have one row per trajectory, and the rows agree
  obtain ⟨hlen, hentry⟩ := trajectoryFromPointsFloat_exact points
  have hn : (trajectoryPointsAtFloat (trajectoryFromPointsFloat points) k).size
      = (points.getD k #[]).size := by
    rw [hsize, ← hlen]
    simp [trajectoryPointsAtFloat]
  refine Array.ext hn fun m hm _ => ?_
  have hm' : m < (points.getD 0 #[]).size := by rwa [hn, hsize] at hm
  have h := (hrow _ m (hlen ▸ hm')).trans (hentry m hm' k hk)
  have hget : ∀ (b : TrajMat 𝕋) (hb : m < b.size), b.getD m #[] = b[m] := fun b hb => by
    unfold Array.getD
    exact dif_pos hb
  have hk' : m < (points.getD k #[]).size := by rwa [hsize]
  rwa [hget _ hm, hget _ hk'] at h

/-- An accepted trajectory keeps the arrays and time points given, and its time points are
nonnegative and nondecreasing. -/
theorem trajectoryMakeFloat_sound [SoundFloatArithmetic 𝕋] (u : Option (Array (TrajMat 𝕋)))
    (x y : Option (Array (Array (TrajMat 𝕋)))) (t : Array 𝕋) (timeStep : Option 𝕋)
    (T : TrajectoryData 𝕋)
    (h : trajectoryMakeFloat u x y t timeStep = .ok T) : -- --- CONCL ---
    (T.u = u ∧ T.x = x ∧ T.y = y ∧ (t.isEmpty = false → T.t = t)) ∧
      (∀ i < T.t.size, 0 ≤ toReal (T.t.getD i zero)) ∧
      ∀ i < T.t.size,
        toReal (T.t.getD (i - 1) zero) ≤ toReal (T.t.getD i zero) := by -- --- PROOF ---
  unfold trajectoryMakeFloat at h
  dsimp only at h
  -- the constructor's time points and its check of them
  generalize ht : trajectoryTimesFloat t _ timeStep = times at h
  cases hc : trajectoryCheckFloat x times timeStep with
  | error e => simp [hc, bind, Except.bind] at h
  | ok v =>
    simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    -- the last check: every time point nonnegative and not below its predecessor
    have hall : (List.range times.size).all (fun i =>
        le zero (times.getD i zero) && (i == 0 || le (times.getD (i - 1) zero)
          (times.getD i zero))) = true := by
      unfold trajectoryCheckFloat at hc
      by_contra hn
      rw [Bool.not_eq_true] at hn
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hn,
        Bool.not_false, if_true] at hc
      revert hc
      repeat' split
      all_goals simp
    rw [List.all_eq_true] at hall
    have hi : ∀ i < times.size, le zero (times.getD i zero) = true ∧
        (i = 0 ∨ le (times.getD (i - 1) zero) (times.getD i zero) = true) := fun i hi => by
      simpa using hall i (List.mem_range.mpr hi)
    refine ⟨⟨rfl, rfl, rfl, fun hne => ?_⟩, fun i h => ?_, fun i h => ?_⟩
    · -- given time points are kept
      change times = t
      simp [← ht, trajectoryTimesFloat, hne]
    · have := toReal_le_of_le (hi i h).1
      rwa [toReal_zero] at this
    · rcases (hi i h).2 with rfl | h'
      · exact le_refl _
      · exact toReal_le_of_le h'

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
