module

public import CORALean.ContDynamics.LinearSysDT.Definitions.ObserveStripCutCora
public import CORALean.ContDynamics.LinearSysDT.Operations.ErrMatFloat
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.ContSet.Interval.Float.Operations.Quotient
public import CORALean.ContSet.Interval.Float.Operations.Times
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBounds
public import CORALean.ContSet.Zonotope.Float.Operations.Plus
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's strip-based observers, in floats

CORA.cpp's strip-based observers (`priv_observe_strip`: FRad-A, FRad-B, PRad-A to PRad-D, VolMin-B):
bit for bit at nearest, and in directed rounding with the errors in the error boxes
(`observeStripBasedCoraFloat_outer`). The strips are `|C x - (y - c_V)| ≤ σ`, `σ` the radius of the
box of `V`; `X₀` is cut by `y(0)`, then the prediction `A R + d(k) + W` by `y(k+1)`, reduced to the
order `ρ` (Girard's) [1, Eq. 4]. The cut: one by one at FRad-A's gain [3, Eq. 38], at the columns of
a gain (PRad-A), all at once at a gain (PRad-B to -D; FRad-B's is an input), or by the candidate of
[4] (VolMin-B; the choice is an input). A strip is cut at `Λ` as [2, Prop. 6]: the center `c + Λ (y
- C c)`, the generators `(I - Λ C) G`, then `Λ diag(σ)`.

## Inputs
* `A` – the state matrix
* `C` – the output matrix
* `cut` – the cut of the steps
* `X₀` – the initial zonotope
* `W` – the disturbance zonotope, mapped by `E`
* `V` – the noise zonotope, mapped by `F`
* `ρ` – the order of the estimates
* `y` – boxes of the measurements without the known part of the output
* `d` – boxes of the known parts of the steps

## Output
* the estimates, one per measurement

## References

* [1] [M. Althoff. "Guaranteed State Estimation in CORA 2021". 8th International Workshop on Applied
      Verification of Continuous and Hybrid Systems (ARCH21),
      2021.](../../../../../references/2021/althoff-arch-state-estimation.md)
* [2] [V. T. H. Le, C. Stoica, T. Alamo, E. F. Camacho and D. Dumur. "Zonotopic guaranteed state
      estimation for uncertain systems". Automatica,
      2013.](../../../../../references/2013/le-automatica-zonotopic-estimation.md)
* [3] [A. Alanwar, J. J. Rath, H. Said, K. H. Johansson and M. Althoff. "Distributed Set-Based
      Observers Using Diffusion Strategies". Journal of the Franklin Institute,
      2023.](../../../../../references/2023/alanwar-jfi-diffusion-observers.md)
* [4] [J. M. Bravo, T. Alamo and E. F. Camacho. "Bounded error identification of systems with
      time-varying parameters". IEEE Transactions on Automatic Control,
      2006.](../../../../../references/2006/bravo-tac-bounded-error-identification.md)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-December-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSysDT

/-- The half-widths of the strips: the radius of the box of `V`, each generator's absolute value
summed from the last, plus the box of its rounding. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_stripWidthsCoraFloat (V : Zonotope (Vec 𝕋 p)) : Vec 𝕋 p :=
  fun i => addUp (sumUp fun j => absolute (V.G j i)) (V.I_error.normMag i)

/-- The gain of FRad-A for the strip of the row `c` and the half-width `s`: `G Gᵀ c / (c G Gᵀ c +
s²)`, `G Gᵀ` and both products summed from the last term. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_gainAlamoFRadCoraFloat (c : Vec 𝕋 n) (s : 𝕋) (Z : Zonotope (Vec 𝕋 n)) : Mat 𝕋 n 1 :=
  let GG : Mat 𝕋 n n := fun a b => sumDown fun j => mulDown (Z.G j a) (Z.G j b)
  let num : Vec 𝕋 n := mulVecDown GG c
  let den := addDown (dotDown c num) (mulDown s s)
  fun a _ => divDown (num a) den

/-- The zonotope `Z` cut by the strips `|C x - y| ≤ σ` at the gain `Λ`: the center `c + Λ (y - C
c)`, the generators `(I - Λ C) G` and then `Λ diag(σ)`, every product summed from the last term. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_intersectStripCoraFloat {q : ℕ} (C : Mat 𝕋 q n) (σ : Vec 𝕋 q) (y : Interval (Vec 𝕋 q))
    (Λ : Mat 𝕋 n q) (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let IM := (LinearSysDT.errMatFloat (fun a b => if a = b then one else zero) Λ C).materialiseMat
  let innovation := (y.minus
    (Interval.mtimesIntervalMat (Interval.point C) (Interval.point Z.c))).materialise
  let c := (Interval.point Z.c).plus (Interval.mtimesIntervalMat (Interval.point Λ) innovation)
  let G := fun l => Interval.mtimesIntervalMat IM (Interval.point (Z.G l))
  let S := fun l => Interval.mtimesIntervalMat (Interval.point Λ)
    (Interval.point fun i => if i = l then σ l else zero)
  Zonotope.ofEntryBounds c.inf c.sup
    (fun a => Fin.append (fun l => (G l).inf a) fun l => (S l).inf a)
    (fun a => Fin.append (fun l => (G l).sup a) fun l => (S l).sup a)
    (Interval.mtimesIntervalMat IM Z.I_error)

/-- The box of `m` copies of the entry `l` of a box. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_spreadCoraFloat {q : ℕ} (m : ℕ) (I : Interval (Vec 𝕋 q)) (l : Fin q) :
    Interval (Vec 𝕋 m) :=
  ⟨fun _ => I.inf l, fun _ => I.sup l⟩

/-- The strips cut one by one, strip `i` at the gain `gain i Z` of the zonotope it cuts. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_cutOneByOneCoraFloat (C : Mat 𝕋 p n) (σ : Vec 𝕋 p)
    (gain : Fin p → Zonotope (Vec 𝕋 n) → Mat 𝕋 n 1) (Z : Zonotope (Vec 𝕋 n))
    (y : Interval (Vec 𝕋 p)) : Zonotope (Vec 𝕋 n) :=
  (List.finRange p).foldl (fun R i => Zonotope.materialise (step_intersectStripCoraFloat
    (fun _ j => C i j) (fun _ => σ i) (step_spreadCoraFloat 1 y i) (gain i R) R)) Z

/-- VolMin-B's candidate for the strip `|c x - y| ≤ s` along the generator `j`: every generator less
its share along `g_j`, `g_j` scaled to the strip's width, the center moved onto the strip along
`g_j`; the zonotope itself if `c g_j` may be `0`. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_bravoCandidateCoraFloat (c : Vec 𝕋 n) (s : 𝕋) (y : Interval (Vec 𝕋 1))
    (Z : Zonotope (Vec 𝕋 n)) (j : Fin Z.h) : Zonotope (Vec 𝕋 n) :=
  let C : Interval (Mat 𝕋 1 n) := Interval.point fun _ => c
  let gj := Interval.point (Z.G j)
  -- `c g_l` of every generator
  let a := (Interval.mtimesIntervalMat (Interval.point fun l => Z.G l)
    (Interval.point c)).materialise
  if ltStrict zero (a.inf j) || ltStrict (a.sup j) zero then
    let over := fun {q : ℕ} (I : Interval (Vec 𝕋 q)) =>
      (I.quotient (step_spreadCoraFloat q a j)).materialise
    let r := over a
    let t := over (y.minus (Interval.mtimesIntervalMat C (Interval.point Z.c)))
    let w := over (Interval.point fun _ : Fin 1 => s)
    let ε := over (Interval.mtimesIntervalMat C Z.I_error)
    let center := (Interval.point Z.c).plus (gj.times (step_spreadCoraFloat n t 0))
    let G := fun l => if l = j then gj.times (step_spreadCoraFloat n w 0)
      else (Interval.point (Z.G l)).minus
        ((gj.times (step_spreadCoraFloat n r l)).plus (Interval.origin n))
    Zonotope.ofEntryBounds center.inf center.sup (fun i l => (G l).inf i) (fun i l => (G l).sup i)
      (Z.I_error.minus (gj.times (step_spreadCoraFloat n ε 0)))
  else Z

/-- The strips cut one by one by VolMin-B, strip `i` by the candidate along the generator `choice
i` (none, or no such generator: the zonotope itself). -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_cutBravoCoraFloat (C : Mat 𝕋 p n) (σ : Vec 𝕋 p) (choice : Fin p → Option ℕ)
    (Z : Zonotope (Vec 𝕋 n)) (y : Interval (Vec 𝕋 p)) : Zonotope (Vec 𝕋 n) :=
  (List.finRange p).foldl (fun R i => match choice i with
    | some j => if h : j < R.h then
        Zonotope.materialise (step_bravoCandidateCoraFloat (C i) (σ i)
          (step_spreadCoraFloat 1 y i) R ⟨j, h⟩) else R
    | none => R) Z

/-- The cut of step `k` of `Z` by the strips of the measurement `y` and the half-widths `σ`. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_cutCoraFloat (C : Mat 𝕋 p n) (σ : Vec 𝕋 p) (cut : LinearSysDT.ObserveStripCutCora 𝕋 n p)
    (k : ℕ) (Z : Zonotope (Vec 𝕋 n)) (y : Interval (Vec 𝕋 p)) : Zonotope (Vec 𝕋 n) :=
  match cut with
  | .alamoFRad =>
    step_cutOneByOneCoraFloat C σ (fun i => step_gainAlamoFRadCoraFloat (C i) (σ i)) Z y
  | .columns L => step_cutOneByOneCoraFloat C σ (fun i _ a _ => L k a i) Z y
  | .gain L => Zonotope.materialise (step_intersectStripCoraFloat C σ y (L k) Z)
  | .bravo choice => step_cutBravoCoraFloat C σ (choice k) Z y

/-- The estimates after the first: the prediction `A R + d + W` cut by the next measurement less
`c_V` and reduced to the order `ρ`, the cut of step `k` first. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_runCoraFloat (A : Mat 𝕋 n n)
    (cut : ℕ → Zonotope (Vec 𝕋 n) → Interval (Vec 𝕋 p) → Zonotope (Vec 𝕋 n))
    (W : Zonotope (Vec 𝕋 n)) (cV : Vec 𝕋 p) (ρ : ℕ) :
    ℕ → Zonotope (Vec 𝕋 n) → List (Interval (Vec 𝕋 p) × Interval (Vec 𝕋 n)) →
      List (Zonotope (Vec 𝕋 n))
  | _, _, [] => []
  | k, R, (y, d) :: rest =>
    let predicted := Zonotope.materialise
      (Zonotope.plus (Zonotope.plus (Zonotope.mtimes A R) (Zonotope.pointIn d)) W)
    let R' := Zonotope.materialise
      (Zonotope.reduceGirard (cut k predicted (y.minus (Interval.point cV))) ρ)
    R' :: step_runCoraFloat A cut W cV ρ (k + 1) R' rest

end LinearSysDT


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The estimates, one per measurement: `X₀` cut by the first, then the cut predictions. -/
def LinearSysDT.observeStripBasedCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n)
    (cut : LinearSysDT.ObserveStripCutCora 𝕋 n p) (X₀ W : Zonotope (Vec 𝕋 n))
    (V : Zonotope (Vec 𝕋 p)) (ρ : ℕ) (y : List (Interval (Vec 𝕋 p)))
    (d : List (Interval (Vec 𝕋 n))) :
    List (Zonotope (Vec 𝕋 n)) :=
  let σ := LinearSysDT.step_stripWidthsCoraFloat V
  let cutAt := LinearSysDT.step_cutCoraFloat C σ cut
  match y with
  | [] => []
  | y₀ :: ys =>
    let R₀ := cutAt 0 X₀ (y₀.minus (Interval.point V.c))
    R₀ :: LinearSysDT.step_runCoraFloat A cutAt W V.c ρ 1 R₀ (ys.zip d)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
