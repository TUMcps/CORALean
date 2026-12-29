import CORALean
import CORALean.Examples.API
import CORALean.Examples.Bench.Registry
import CORALean.Examples.BenchFlint
import CORALean.Global.Float.Instances.Flint.API
import CORALean.Examples.Oracle.Run
import CORALean.Examples.Oracle.Ops.Reach
import CORALean.Examples.Oracle.Ops.FromRound
import CORALean.Examples.Oracle.Ops.ZonotopeOps
import CORALean.Examples.Oracle.Ops.Enclosure
import CORALean.Examples.Oracle.Ops.ClassOps
import CORALean.Examples.Bench.OracleUnsound

/-!
# No library result rests on the bench's false axiom, and `trustedFlint` stays opt-in

Run by `scripts/check-axioms.sh` through `lake env lean`, against a built tree
— importing `Examples.BenchFlint` here needs no FLINT, since `lake env lean`
only elaborates, never links. `CORALean.Examples.Bench.NearestUnsound` assumes
`nearestUnsound`, FALSE by design, so that the unchanged library runs on
round-to-nearest as CORA does. A false axiom taints exactly the declarations
whose proof terms reach it, and `Lean.collectAxioms` is what says which those
are. `CORALean.Global.Float.Instances.Flint` assumes `trustedFlint` instead,
true but opt-in: the same sweep says whether anything outside that backend and
its bench reaches it, whether or not the axiom itself is true. Twelve questions:

1. Are `trustedHardware`, `nearestUnsound` and `trustedFlint` the only axioms
   any `CORALean` module declares?
2. Do the library's headline guarantees, named below, avoid `nearestUnsound`?
3. Does any declaration of any `CORALean` module outside `Examples/Bench/` reach
   it? The sweep reads the axiom sets Lean stored in each olean: a lookup each.
4. Do the two instantiations in `NearestUnsound.Tainted` reach it? The positive
   control: a check that cannot see a taint would pass 2 and 3 vacuously.
5. Does any declaration of any `CORALean` module outside `Flint/` and
   `Examples/BenchFlint` reach `trustedFlint`? The same sweep as 3, for the
   opt-in backend, over the whole tree rather than only outside the bench,
   since `Flint` is not itself part of the bench.
6. Does `BenchFlint.reachFloat_outer_flint` reach `trustedFlint`? The positive
   control 4 is for `nearestUnsound`, here for `trustedFlint`.

7. Does anything `lake exe oracle` runs, by entry declaration, reach `nearestUnsound` or
   `trustedFlint`? Its modules are imported here, not the root `Examples/Oracle.lean`, whose `main`
   would clash with the bench's; `Oracle.lean`'s `main` is `run sounds`, so `run` and `sounds`
   cover it. Question 3 sweeps these modules too, but a by-name list says what the executable is.
8. Does `Bench.OracleUnsound.dtypes` reach `nearestUnsound`? The positive control for 7: the
   unsound executable is the same code with one more dtype, so a check that cannot see that
   dtype's taint would pass 7 vacuously.

9. Does every oracle handler that builds on a hand-made model keep to `nearest`? A *model*
   (`NonlinearSys.FloatModel`, `FloatHessModel`, ...) is a structure with an `Encloses` Prop beside
   it, the hypothesis of its soundness theorems, which no proof discharges when the model is built
   at run time from a request. The sweep finds every `CORALean.Oracle.handle*` whose definition,
   transitively through definitions, mentions such a structure (a name `M…Model` with a constant
   `M…Model.Encloses`), and requires it to reach `DtypeOps.requireUnguaranteed`, the refusal at
   every dtype with a guarantee, or to rest on a proof: it builds its model by `dynModelFloat`,
   proved to enclose the dynamics with no hypothesis (`dynModelFloat_encloses`, required to exist),
   and for each algorithm `X` on the model that it or its private helpers name (`FloatModel.X`,
   `FloatHessModel.X`, but for the domain check `domHull`) the theorem `dynModelFloat_X_outer`
   exists. Six algorithms are listed by hand: the closed loops with a network, `reachTreesFloat` and
   `reachPolyTreesFloat`, the hybrid reaches, `ExprAutomaton.reachSoundFloat` and
   `RegionAutomaton.reachFloat`, and those of a differential-algebraic system,
   `NonlinDASys.reachLoopFloat` and the Newton test `newtonTestTrees`, build their models from the
   trees themselves (the last two at `dynModelFloat`) and must have their theorems (`_outer`,
   `newtonTestTrees_root`), whose statements must name them.
   The positive control is the set of handlers found: it must not be empty, and each is shown.

10. Does every oracle handler that runs CORA.cpp's simplex solver (`linprogFloat`, untrusted: it
   branches on rounded values) either keep to `nearest` or check the solver's answers? The sweep
   finds every `CORALean.Oracle.handle*` whose definition reaches `linprogFloat`, through its
   private helpers too, and requires it to reach `DtypeOps.requireNearestSolver`, the refusal at
   every dtype with a guarantee, or `LinProg.certify`, which keeps of the solver's answers only
   what an exact check proves (`LinProg.certify_sound`, required to exist). Nothing is listed by
   hand; the positive control is the set of handlers found, not empty, each shown.

11. Does every oracle op that runs the set-based verification `SetBasedNet.verify` or its
   heuristics `SetBasedNet.computeHeuristic` rest on a proof? An op (a declaration of
   `CORALean.Oracle` whose definition names one of them) must reach `DtypeOps.requireUnguaranteed`,
   or, for `verify`, reach `step_requireProvedVerify` and pass the enclosures
   `ReluLayer.enclosures` with the boundings `SetBasedNet.zonotopeBounding` and
   `SetBasedNet.crownBounding`, which `SetBasedNet.verify_encloseChain_verified` and
   `SetBasedNet.verify_crownBounding_verified` are about, or on a chain with sigmoid or tanh
   `ActNet.enclosures` with `zonotopeBounding` or `ActNet.crownBounding`, which
   `SetBasedNet.verify_actNet_verified` and `SetBasedNet.verify_actNet_crown_verified` are about;
   for `computeHeuristic`,
   `SetBasedNet.computeHeuristic_candidate` has no hypothesis. The theorems must exist and avoid
   both axioms. An op that runs `SetBasedNet.verifyCrownBab` or `SetBasedNet.verifyReluBab` needs
   the gate alone: `SetBasedNet.verifyCrownBab_verified` and `SetBasedNet.verifyReluBab_verified`
   are about every option. The ops read a network with skip
   connections as a list of layers, so the `..._graph_verified` theorems must exist too. The
   positive control:
   `verifyZonotackOp`, `verifyActNetOp`, `verifyCrownBabOp`, `verifyReluBabOp` and
   `verifyHeuristicOp` must be among the ops found.

12. Does every oracle handler that runs a Krylov reach rest on a proof? A handler that reaches
   `LinearSys.reachKrylovFloat` (CORA's steps on supplied exponentials, no theorem) must reach
   `DtypeOps.requireUnguaranteed`; one that reaches only `LinearSys.reachKrylovSoundFloat` serves
   every dtype, so `LinearSys.reachKrylovSoundFloat_outer` must exist and avoid both axioms. The
   positive control: `handleLinearSysReachKrylov` and `handleLinearSysReachKrylovSound` must be
   among the handlers found.

13. Does every oracle handler that runs a linear reach with supplied matrices rest on a proof? A
   handler that reaches `LinearSys.reachAdaptiveTuningFloat`, `standardStepsFloat`,
   `wrappingFreeStepsFloat` or `blockStepFloat` (exponentials and corrections supplied, no theorem)
   must reach `DtypeOps.requireUnguaranteed`; one that reaches only
   `LinearSys.reachAdaptiveSoundFloat`, `LinearSys.reachStandardSoundFloat` or
   `LinearSys.reachStandardPolySoundFloat` serves every dtype, so their `_outer` theorems must exist
   and avoid both axioms. The positive control: the ops' handlers by name must be among the handlers found.

Every failure is an error, so `lean` exits nonzero.
-/

open Lean Elab Command

/-- The false axiom of the bench's round-to-nearest baseline. -/
def unsoundAxiom : Name := `CORALean.Bench.nearestUnsound

/-- What the optional FLINT backend assumes: true, unlike `unsoundAxiom`, but opt-in
the same way -- see `Global/Float/Instances/Flint/Definitions/Axioms.lean`. -/
def flintAxiom : Name := `CORALean.Float.Flint.trustedFlint

/-- The whole of what CORALean assumes: the hardware, false (`not_isTrustedHardware`); the
baseline, false by design; the optional FLINT backend, true but opt-in. -/
def allowedAxioms : Array Name :=
  #[`CORALean.Float.Binary64.trustedHardware, unsoundAxiom, flintAxiom]

/-- The guarantees a reader of the paper relies on, by their full names. -/
def headlineTheorems : Array Name := #[
  `CORALean.LinearSys.reachWrappingFreeFloat_outer,
  `CORALean.LinearSys.reachFloat_outer,
  `CORALean.LinearSys.reachFloat_timePoint_outer,
  `CORALean.LinearSys.reachFloatInput_outer,
  `CORALean.LinearSys.reachFloatInput_timePoint_outer,
  `CORALean.LinearSys.reachWrappingFreeFloatInput_outer,
  `CORALean.LinearSys.reach_outer,
  `CORALean.LinearSys.holds_of_check,
  `CORALean.LinearSys.holds_of_check_wrappingFree,
  `CORALean.Reach.holds_of_check,
  `CORALean.Specification.check_sound,
  `CORALean.NeuralNetwork.enclose_outer,
  `CORALean.NeuralNetwork.Encloses.enclose_outer,
  `CORALean.NeuralNetwork.holds_of_enclose,
  `CORALean.NeuralNetwork.holds_of_check,
  `CORALean.Float.Zonotope.mtimesIntervalMat_outer,
  `CORALean.Float.Interval.mtimesIntervalMat_outer,
  `CORALean.Float.instSoundFloatArithmeticFloat]

/-- The positive controls: `reachFloat_outer` at `NearestFloat` and `NearestDyadic 24`. -/
def taintedTheorems : Array Name := #[
  `CORALean.Bench.NearestUnsound.reachFloat_outer_nearestFloat,
  `CORALean.Bench.NearestUnsound.reachFloat_outer_nearestDyadic]

/-- The positive control for `trustedFlint`: `reachFloat_outer` at `Flint 53`. -/
def flintTheorems : Array Name := #[`CORALean.Bench.reachFloat_outer_flint]

/-- What `lake exe oracle` runs, by entry: `main` is `run sounds`, `run` loops on `respond`,
which is `handleRequest` and so `handleOp` and one handler per op. -/
def oracleEntries : Array Name := #[
  `CORALean.Oracle.run, `CORALean.Oracle.respond, `CORALean.Oracle.handleRequest,
  `CORALean.Oracle.handleOp, `CORALean.Oracle.sounds,
  `CORALean.Oracle.handleFrom, `CORALean.Oracle.handleRoundTo, `CORALean.Oracle.handleMtimes,
  `CORALean.Oracle.handleMtimesInterval, `CORALean.Oracle.handlePlus,
  `CORALean.Oracle.handlePlusBox, `CORALean.Oracle.handleLinComb, `CORALean.Oracle.handleReduce,
  `CORALean.Oracle.handleInterval, `CORALean.Oracle.handleEnclosure,
  `CORALean.Oracle.handleLinearSysReach]

/-- The positive control for `oracleEntries`: the unsound oracle's dtypes, which add `nearest`. -/
def oracleUnsoundTaints : Array Name := #[`CORALean.Bench.OracleUnsound.dtypes]

/-- Whether module `m` is CORALean's, and whether it is library code, outside
the bench -- `BenchFlint`/`BenchFlintMain` count as bench here too, even
though they sit beside `Examples/Bench/` rather than inside it (so that file
stays untouched): `dispatchFlint` calls the shared `runAt`, which reaches
`nearestUnsound` whenever `args.experiment = "nn-float32"`, exactly as
`Registry.lean`'s own `dispatch` does, and that is the bench harness's
intended baseline row, not a leak into the library. -/
def isOurs (m : Name) : Bool := (`CORALean).isPrefixOf m
def isLibraryModule (m : Name) : Bool :=
  isOurs m && !(`CORALean.Examples.Bench).isPrefixOf m &&
    m != `CORALean.Examples.BenchFlint && m != `CORALean.Examples.BenchFlintMain

/-- Whether `m` is the FLINT backend or its bench, the only modules that may
reach `trustedFlint` -- `Flint/` sits under `Global/Float/Instances`, not
under `Examples/Bench/`, so this is not `isLibraryModule`'s exclusion. -/
def isFlintAllowed (m : Name) : Bool :=
  (`CORALean.Global.Float.Instances.Flint).isPrefixOf m ||
    m == `CORALean.Examples.BenchFlint || m == `CORALean.Examples.BenchFlintMain

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames                  -- hoisted: `header` is not free
  let moduleOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (modules[·.toNat]!)
  -- 1. every axiom a CORALean module declares, found rather than listed
  let declared := env.constants.fold (init := #[]) fun acc n ci =>
    if ci matches .axiomInfo _ && ((moduleOf n).map isOurs).getD false then acc.push n else acc
  logInfo m!"check-axioms: CORALean declares the axioms {declared}"
  for n in declared do
    unless allowedAxioms.contains n do logError m!"{n}: an axiom nobody allowed"
  unless declared.contains unsoundAxiom do
    logError m!"{unsoundAxiom} not found — renamed? update scripts/check-axioms.lean"
  unless declared.contains flintAxiom do
    logError m!"{flintAxiom} not found — renamed? update scripts/check-axioms.lean"
  -- 2. the headline guarantees, by name
  for n in headlineTheorems do
    unless env.contains n do
      logError m!"{n}: not found — renamed? update scripts/check-axioms.lean"
      continue
    let axs ← collectAxioms n
    if axs.contains unsoundAxiom then logError m!"TAINTED {n} depends on {unsoundAxiom}"
    else logInfo m!"ok      {n}: {axs}"
  -- 3. the sweep: every declaration of every library module
  let mut swept : Nat := 0
  let mut tainted : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    unless ((moduleOf n).map isLibraryModule).getD false do continue
    swept := swept + 1
    if (← collectAxioms n).contains unsoundAxiom then tainted := tainted.push n
  if tainted.isEmpty then
    logInfo m!"ok      {swept} library declarations outside Examples/Bench: none reaches it"
  else
    logError m!"TAINTED {tainted.size} library declarations reach {unsoundAxiom}: \
      {tainted.toList.take 20}"
  -- 4. the positive control: the taint must be visible where it is meant to be
  for n in taintedTheorems do
    unless env.contains n do
      logError m!"{n}: not found — the positive control is missing"
      continue
    if (← collectAxioms n).contains unsoundAxiom then
      logInfo m!"ok      {n} reaches {unsoundAxiom}, as it must"
    else
      logError m!"{n} should reach {unsoundAxiom} and does not — the check sees no taint"
  -- 5. the sweep, for `trustedFlint`: every declaration of every module outside
  -- the FLINT backend and its bench, over the whole tree rather than only
  -- outside `Examples/Bench/`, since `Flint/` sits elsewhere
  let mut sweptFlint : Nat := 0
  let mut reachedFlint : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    unless ((moduleOf n).map isOurs).getD false do continue
    if ((moduleOf n).map isFlintAllowed).getD false then continue
    sweptFlint := sweptFlint + 1
    if (← collectAxioms n).contains flintAxiom then reachedFlint := reachedFlint.push n
  if reachedFlint.isEmpty then
    logInfo m!"ok      {sweptFlint} declarations outside Flint/BenchFlint: none reaches {flintAxiom}"
  else
    logError m!"{reachedFlint.size} declarations reach {flintAxiom} outside the opt-in backend: \
      {reachedFlint.toList.take 20}"
  -- 6. the positive control for `trustedFlint`
  for n in flintTheorems do
    unless env.contains n do
      logError m!"{n}: not found — the positive control is missing"
      continue
    if (← collectAxioms n).contains flintAxiom then
      logInfo m!"ok      {n} reaches {flintAxiom}, as it must"
    else
      logError m!"{n} should reach {flintAxiom} and does not — the check sees no reach"
  -- 7. the oracle, by entry declaration: neither the false axiom nor FLINT
  for n in oracleEntries do
    unless env.contains n do
      logError m!"{n}: not found — renamed? update scripts/check-axioms.lean"
      continue
    let axs ← collectAxioms n
    if axs.contains unsoundAxiom || axs.contains flintAxiom then
      logError m!"TAINTED oracle entry {n} depends on {unsoundAxiom} or {flintAxiom}"
    else logInfo m!"ok      oracle {n}: {axs}"
  -- 8. the positive control for 7
  for n in oracleUnsoundTaints do
    unless env.contains n do
      logError m!"{n}: not found — the positive control is missing"
      continue
    if (← collectAxioms n).contains unsoundAxiom then
      logInfo m!"ok      {n} reaches {unsoundAxiom}, as it must"
    else
      logError m!"{n} should reach {unsoundAxiom} and does not — the oracle check sees no taint"

/-- The constants a declaration's type and (for a definition) value mention, one step. -/
def usedConstants (ci : ConstantInfo) : Array Name :=
  let fromExpr (e : Expr) : Array Name := e.foldConsts #[] fun c acc => acc.push c
  let v := match ci with
    | .defnInfo d => fromExpr d.value
    | _ => #[]
  fromExpr ci.type ++ v

/-- Whether `n` is a model structure or one of its parts (constructor, field, method): a prefix
of `n` ends in `Model` and has an `Encloses` Prop beside it. -/
def isModelPart (env : Environment) (n : Name) : Bool := Id.run do
  let mut p := n
  while !p.isAnonymous do
    if p.isStr && p.getString!.endsWith "Model" && env.contains (p ++ `Encloses) then return true
    p := p.getPrefix
  return false

/-- The names reachable from `root` through types and definition values, inside CORALean (the
library's model structures are CORALean's own). -/
partial def closureOf (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => continue
    | some ci =>
      for c in usedConstants ci do
        if !seen.contains c && (`CORALean).isPrefixOf c then todo := todo.push c
  return seen

/-- `closureOf`, through CORALean's private declarations too (a handler's `aux_` helpers). -/
partial def closureWithPrivate (env : Environment) (root : Name) : NameSet := Id.run do
  let ours (c : Name) : Bool :=
    (`CORALean).isPrefixOf c || (toString c).startsWith "_private.CORALean"
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => continue
    | some ci =>
      for c in usedConstants ci do
        if !seen.contains c && ours c then todo := todo.push c
  return seen

/-- The algorithms on a model of a continuous system that the oracle's `root` names, in its own body
or in that of an oracle definition it calls: definitions of `FloatModel` or `FloatHessModel`, not the
structures' own parts, but for the domain check `domHull`. -/
def modelOpsNamed (env : Environment) (root : Name) : Array Name := Id.run do
  let oracle (c : Name) : Bool := (`CORALean.Oracle).isPrefixOf c ||
    ((toString c).startsWith "_private.CORALean.Examples.Oracle")
  let mut ops : NameSet := {}
  for n in (closureWithPrivate env root).toList.filter oracle do
    let some ci := env.find? n | continue
    for c in usedConstants ci do
      let p := c.getPrefix
      unless p == `CORALean.NonlinearSys.FloatModel || p == `CORALean.NonlinearSys.FloatHessModel do
        continue
      unless c.isStr && (env.find? c matches some (.defnInfo _)) do continue
      if env.isProjectionFn c || c.getString! == "domHull" then continue
      ops := ops.insert c
  return ops.toArray

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let moduleOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (modules[·.toNat]!)
  let gate : Name := `CORALean.Oracle.DtypeOps.requireUnguaranteed
  unless env.contains gate do logError m!"{gate}: not found — renamed? update scripts/check-axioms.lean"
  -- the proved model, and the algorithms on a model that a handler names itself
  let model : Name := `CORALean.NonlinearSys.dynModelFloat
  -- the closed loops and the hybrid reach build their model themselves, from the trees of the plant
  -- or of the locations, and each has its own theorem, about the definition itself
  let loops : List (Name × Name) := [
    (`CORALean.NeurNetContrSys.reachTreesFloat, `CORALean.NeurNetContrSys.reachTreesFloat_outer),
    (`CORALean.NeurNetContrSys.reachPolyTreesFloat,
      `CORALean.NeurNetContrSys.reachPolyTreesFloat_outer),
    (`CORALean.NeurNetContrSys.falsifyTreesFloat,
      `CORALean.NeurNetContrSys.falsifyTreesFloat_sound),
    (`CORALean.ExprAutomaton.reachSoundFloat, `CORALean.ExprAutomaton.reachSoundFloat_outer),
    (`CORALean.RegionAutomaton.reachFloat, `CORALean.RegionAutomaton.reachFloat_outer),
    (`CORALean.NonlinDASys.reachLoopFloat,
      `CORALean.NonlinDASys.dynModelFloat_reachLoopFloat_outer),
    (`CORALean.NonlinDASys.newtonTestTrees, `CORALean.NonlinDASys.newtonTestTrees_root),
    -- the output set and the distance of a linearization evaluate the trees themselves; the
    -- observer takes the model of the trees (`dynModelThirdFloat_encloses`)
    (`CORALean.NonlinearSys.outputSetFloat, `CORALean.NonlinearSys.outputSetFloat_outer),
    (`CORALean.NonlinearSys.linearizeDistanceFloat,
      `CORALean.NonlinearSys.linearizeDistanceFloat_sound),
    (`CORALean.NonlinearSysDT.observeStripBasedCoraFloat,
      `CORALean.NonlinearSysDT.observeStripBasedCoraFloat_outer)]
  for t in [model, `CORALean.NonlinearSys.dynModelFloat_encloses] ++
      loops.flatMap fun l => [l.1, l.2] do
    unless env.contains t do logError m!"{t}: not found — renamed? update scripts/check-axioms.lean"
  for (loop, loopThm) in loops do
    if let some ci := env.find? loopThm then
      unless ci.type.getUsedConstants.contains loop do
        logError m!"{loopThm} does not speak of {loop}"
  let mut found : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    unless ((moduleOf n).map isOurs).getD false do continue
    unless (`CORALean.Oracle).isPrefixOf n && n.isStr && n.getString!.startsWith "handle" do continue
    let cl := closureOf env n
    if cl.toList.any (isModelPart env) then
      found := found.push n
      if cl.contains gate then logInfo m!"ok      {n} builds on a model and keeps to `nearest`"
      else
        let ops := modelOpsNamed env n
        let thmOf (o : Name) : Name :=
          `CORALean.NonlinearSys ++ Name.mkSimple s!"dynModelFloat_{o.getString!}_outer"
        let missing := ops.filter fun o => !env.contains (thmOf o)
        if (closureWithPrivate env n).contains model && !ops.isEmpty && missing.isEmpty then
          logInfo m!"ok      {n} runs {ops} on `dynModelFloat`, each with its theorem"
        else if let some (loop, loopThm) := loops.find? fun l => ops.isEmpty &&
            (closureWithPrivate env n).contains l.1 && env.contains l.2 then
          logInfo m!"ok      {n} runs `{loop}` on the trees of the request: {loopThm}"
        else logError m!"{n} builds on a hand-made model (its soundness rests on an `Encloses` \
          hypothesis nobody proves), or runs {missing} with no `dynModelFloat_…_outer`, and does \
          not call `DtypeOps.requireUnguaranteed`"
  if found.isEmpty then
    logError m!"no oracle handler builds on a model — the check sees nothing, or the model ops \
      were removed: update scripts/check-axioms.lean"

-- 10. the handlers that run the untrusted solver keep to `nearest` or check its answers
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let moduleOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (modules[·.toNat]!)
  let solver : Name := `CORALean.linprogFloat
  let refuse : Name := `CORALean.Oracle.DtypeOps.requireNearestSolver
  let certify : Name := `CORALean.LinProg.certify
  let exact : Name := `CORALean.LinProg.certifyExact
  -- the checks of the solver's factors in exact arithmetic, each with its theorem
  let factors : List (Name × Name) := [
    (`CORALean.ExactConZonotope.memberCertified, `CORALean.ExactConZonotope.memberCertified_sound),
    (`CORALean.ExactConZonotope.interiorCertified,
      `CORALean.ExactConZonotope.interiorCertified_sound)]
  for t in [solver, refuse, certify, `CORALean.LinProg.certify_sound, exact,
      `CORALean.LinProg.certifyExact_sound] ++ factors.flatMap fun f => [f.1, f.2] do
    unless env.contains t do logError m!"{t}: not found — renamed? update scripts/check-axioms.lean"
  let mut found : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    unless ((moduleOf n).map isOurs).getD false do continue
    unless (`CORALean.Oracle).isPrefixOf n && n.isStr && n.getString!.startsWith "handle" do continue
    let cl := closureWithPrivate env n
    if cl.contains solver then
      found := found.push n
      let (r, c) := (cl.contains refuse, cl.contains certify || cl.contains exact)
      if r && c then logInfo m!"ok      {n} runs the solver behind both gates (a dispatcher)"
      else if r then logInfo m!"ok      {n} runs the solver and keeps to `nearest`"
      else if c then
        logInfo m!"ok      {n} runs the solver and checks its answers by `LinProg.certify(Exact)`"
      else if let some (check, checkThm) := factors.find? fun f => cl.contains f.1 then
        logInfo m!"ok      {n} runs the solver and checks its factors by `{check}`: {checkThm}"
      else logError m!"{n} runs `linprogFloat` (untrusted) and neither calls \
        `DtypeOps.requireNearestSolver` nor checks the answers by `LinProg.certify(Exact)`"
  if found.isEmpty then
    logError m!"no oracle handler runs `linprogFloat` — the check sees nothing, or the ops were \
      removed: update scripts/check-axioms.lean"

-- 11. the ops of the set-based verification: proved, or kept to `nearest`
run_cmd do
  let env ← getEnv
  let unguarded : Name := `CORALean.Oracle.DtypeOps.requireUnguaranteed
  let verifyGate : Name := `CORALean.Oracle.step_requireProvedVerify
  let verifyDef : Name := `CORALean.Float.SetBasedNet.verify
  let chain : Name := `CORALean.Float.ReluLayer.enclosures
  let verifyThm : Name := `CORALean.Float.SetBasedNet.verify_encloseChain_verified
  let crownThm : Name := `CORALean.Float.SetBasedNet.verify_crownBounding_verified
  -- on a chain with sigmoid or tanh, `verify` with the zonotope's bounding
  let actChain : Name := `CORALean.Float.ActNet.enclosures
  let actThm : Name := `CORALean.Float.SetBasedNet.verify_actNet_verified
  let actCrownThm : Name := `CORALean.Float.SetBasedNet.verify_actNet_crown_verified
  let boundings : List Name := [`CORALean.Float.SetBasedNet.zonotopeBounding,
    `CORALean.Float.SetBasedNet.crownBounding]
  let babDef : Name := `CORALean.Float.SetBasedNet.verifyCrownBab
  let babThm : Name := `CORALean.Float.SetBasedNet.verifyCrownBab_verified
  let reluDef : Name := `CORALean.Float.SetBasedNet.verifyReluBab
  let reluThm : Name := `CORALean.Float.SetBasedNet.verifyReluBab_verified
  -- the same on graphs, whose layers `ReluGraph.layers` lists
  let graphThms : List Name := [`CORALean.Float.SetBasedNet.verify_encloseChain_graph_verified,
    `CORALean.Float.SetBasedNet.verify_crownBounding_graph_verified,
    `CORALean.Float.SetBasedNet.verifyCrownBab_graph_verified,
    `CORALean.Float.SetBasedNet.verifyReluBab_graph_verified]
  let heurDef : Name := `CORALean.Float.SetBasedNet.computeHeuristic
  let heurThm : Name := `CORALean.Float.SetBasedNet.computeHeuristic_candidate
  for t in [unguarded, verifyGate, verifyDef, chain, verifyThm, crownThm, babDef,
      babThm, reluDef, reluThm, heurDef, heurThm, actChain, actThm, actCrownThm] ++ boundings ++ graphThms do
    unless env.contains t do logError m!"{t}: not found — renamed? update scripts/check-axioms.lean"
  for t in [verifyThm, crownThm, babThm, reluThm, heurThm, actThm, actCrownThm] ++ graphThms do
    if env.contains t then
      let axs ← collectAxioms t
      if axs.contains unsoundAxiom || axs.contains flintAxiom then
        logError m!"{t} depends on {unsoundAxiom} or {flintAxiom}"
  let mut found : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless (`CORALean.Oracle).isPrefixOf n do continue
    let used := usedConstants ci
    let runsVerify := used.contains verifyDef
    let runsBab := used.contains babDef
    let runsRelu := used.contains reluDef
    let runsHeur := used.contains heurDef
    unless runsVerify || runsBab || runsRelu || runsHeur do continue
    found := found.push n
    let cl := closureOf env n
    if cl.contains unguarded then logInfo m!"ok      {n} runs the verification and keeps to `nearest`"
    else if runsVerify && used.contains actChain then
      if cl.contains verifyGate && boundings.head?.any used.contains then
        logInfo m!"ok      {n} serves every dtype: {[actThm, actCrownThm]}"
      else logError m!"{n} runs `SetBasedNet.verify` on `{actChain}` without \
        `step_requireProvedVerify` or the bounding `{actThm}` is about"
    else if runsVerify && !(cl.contains verifyGate && used.contains chain &&
        boundings.all used.contains) then
      logError m!"{n} runs `SetBasedNet.verify` at a guaranteed dtype without \
        `step_requireProvedVerify` on `ReluLayer.enclosures` and the boundings `{verifyThm}` \
        and `{crownThm}` are about"
    else if (runsBab || runsRelu) && !cl.contains verifyGate then
      logError m!"{n} runs `{if runsBab then babDef else reluDef}` at a guaranteed dtype without `step_requireProvedVerify`"
    else logInfo m!"ok      {n} serves every dtype: {if runsBab then [babThm] else if runsRelu then [reluThm] else if runsVerify then [verifyThm, crownThm] else [heurThm]}"
  for n in [`CORALean.Oracle.verifyZonotackOp, `CORALean.Oracle.verifyActNetOp,
      `CORALean.Oracle.verifyCrownBabOp,
      `CORALean.Oracle.verifyReluBabOp,
      `CORALean.Oracle.verifyHeuristicOp] do
    unless found.contains n do
      logError m!"{n} is not among the ops found — the check sees nothing: update \
        scripts/check-axioms.lean"

-- 12. the ops of the Krylov reach: proved, or kept to `nearest`
run_cmd do
  let env ← getEnv
  let unguarded : Name := `CORALean.Oracle.DtypeOps.requireUnguaranteed
  let model : Name := `CORALean.LinearSys.reachKrylovFloat
  let sound : Name := `CORALean.LinearSys.reachKrylovSoundFloat
  let soundThm : Name := `CORALean.LinearSys.reachKrylovSoundFloat_outer
  for t in [unguarded, model, sound, soundThm] do
    unless env.contains t do logError m!"{t}: not found — renamed? update scripts/check-axioms.lean"
  if env.contains soundThm then
    let axs ← collectAxioms soundThm
    if axs.contains unsoundAxiom || axs.contains flintAxiom then
      logError m!"{soundThm} depends on {unsoundAxiom} or {flintAxiom}"
  let mut found : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    unless (`CORALean.Oracle).isPrefixOf n && n.isStr && n.getString!.startsWith "handle" do continue
    let cl := closureWithPrivate env n
    let (runsModel, runsSound) := (cl.contains model, cl.contains sound)
    unless runsModel || runsSound do continue
    found := found.push n
    if runsModel && !cl.contains unguarded then
      logError m!"{n} runs `{model}` (CORA's Krylov reach, no theorem) and does not call \
        `DtypeOps.requireUnguaranteed`"
    else if runsModel && runsSound then
      logInfo m!"ok      {n} runs both Krylov reaches behind the refusal (a dispatcher)"
    else if runsModel then logInfo m!"ok      {n} runs CORA's Krylov reach and keeps to `nearest`"
    else logInfo m!"ok      {n} serves every dtype: {soundThm}"
  for n in [`CORALean.Oracle.handleLinearSysReachKrylov,
      `CORALean.Oracle.handleLinearSysReachKrylovSound] do
    unless found.contains n do
      logError m!"{n} is not among the handlers found — the check sees nothing: update \
        scripts/check-axioms.lean"

-- 13. the ops of the linear reach with supplied matrices: proved, or kept to `nearest`
run_cmd do
  let env ← getEnv
  let unguarded : Name := `CORALean.Oracle.DtypeOps.requireUnguaranteed
  let models : List Name := [`CORALean.LinearSys.reachAdaptiveTuningFloat,
    `CORALean.LinearSys.standardStepsFloat, `CORALean.LinearSys.wrappingFreeStepsFloat,
    `CORALean.LinearSys.blockStepFloat]
  let sound : List (Name × Name) := [(`CORALean.LinearSys.reachAdaptiveSoundFloat,
      `CORALean.LinearSys.reachAdaptiveSoundFloat_outer),
    (`CORALean.LinearSys.reachStandardSoundFloat, `CORALean.LinearSys.reachStandardSoundFloat_outer),
    (`CORALean.LinearSys.reachStandardPolySoundFloat,
      `CORALean.LinearSys.reachStandardPolySoundFloat_outer)]
  for t in unguarded :: models ++ sound.map Prod.fst ++ sound.map Prod.snd do
    unless env.contains t do logError m!"{t}: not found — renamed? update scripts/check-axioms.lean"
  for (_, t) in sound do
    if env.contains t then
      let axs ← collectAxioms t
      if axs.contains unsoundAxiom || axs.contains flintAxiom then
        logError m!"{t} depends on {unsoundAxiom} or {flintAxiom}"
  let mut found : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    unless (`CORALean.Oracle).isPrefixOf n && n.isStr && n.getString!.startsWith "handle" do continue
    let cl := closureWithPrivate env n
    let runsModel := models.any cl.contains
    let runsSound := sound.filter fun p => cl.contains p.1
    unless runsModel || !runsSound.isEmpty do continue
    found := found.push n
    if runsModel && !cl.contains unguarded then
      logError m!"{n} runs a reach on supplied matrices (no theorem) and does not call \
        `DtypeOps.requireUnguaranteed`"
    else if runsModel then logInfo m!"ok      {n} runs supplied matrices behind the refusal"
    else logInfo m!"ok      {n} serves every dtype: {runsSound.map Prod.snd}"
  for n in [`CORALean.Oracle.handleReachAdaptive, `CORALean.Oracle.handleStandardSteps,
      `CORALean.Oracle.handleWrappingFreeSteps, `CORALean.Oracle.handleBlockStep,
      `CORALean.Oracle.handleLinearSysReachAdaptiveSound,
      `CORALean.Oracle.handleLinearSysReachStandardSound] do
    unless found.contains n do
      logError m!"{n} is not among the handlers found — the check sees nothing: update \
        scripts/check-axioms.lean"
