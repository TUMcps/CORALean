module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The options of the float attacks of verify

What `Float.SetBasedNet.verifyPgd` reads of CORA.cpp's `NnVerifyOptions` for the attacks `"pgd"`,
`"fgsm"` and `"center"` of `neuralNetwork/verify` (`priv_verify_attacks.cpp`): the sign steps
(`pgd_steps`, `pgd_step_size(s)`, `pgd_decay`, `pgd_decay_at`, `pgd_step_decay`,
`pgd_momentum`), the restarts (`pgd_restarts`, `pgd_targeted`), the hops and the polish by Adam,
`max_candidates`, and what the attack takes from outside in CORA.cpp's deterministic mode: the
memory's batch (`attack_batch`), the number of rounds instead of the deadline, the constants of
the polish and the powers `0.9^s` and `0.999^s` of the C library's `pow` (Adam's bias correction).
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The options of CORA.cpp's attacks `"pgd"`, `"fgsm"` and `"center"` that its float loop reads. -/
structure SetBasedNet.PgdOptions (𝕋 : Type) where
  /-- The attack `"center"`: the center of every interval, once. -/
  center : Bool
  /-- `pgd_steps`: the sign steps of a round. -/
  steps : ℕ
  /-- `pgd_restarts`: the samples per interval (or per interval and polytope) of a round. -/
  restarts : ℕ
  /-- `pgd_targeted`: a sample per polytope of its interval's case, aiming at that polytope. -/
  targeted : Bool
  /-- `pgd_step_sizes` (else `[pgd_step_size]`): the fraction of the radius, cycled per restart. -/
  sizes : List 𝕋
  /-- `pgd_decay`, at the steps `⌊f · steps⌋` of the fractions `f` of `pgd_decay_at`. -/
  decay : 𝕋
  decayAt : List 𝕋
  /-- `pgd_step_decay`: the factor of the step after every step, if below one. -/
  stepDecay : 𝕋
  /-- `pgd_momentum`: the sign of the running mean of the gradients, if above zero. -/
  momentum : 𝕋
  /-- `pgd_hops`, `pgd_hop_steps`, `pgd_hop_keep`, `pgd_hop_jumps`: the hops after a round. -/
  hops : ℕ
  hopSteps : ℕ
  hopKeep : ℕ
  hopJumps : List 𝕋
  /-- `pgd_polish_steps`, `pgd_polish_step`, `pgd_polish_keep`, `pgd_polish_every`: Adam's
  steps from the best points. -/
  polishSteps : ℕ
  polishStep : 𝕋
  polishKeep : ℕ
  polishEvery : ℕ
  /-- `max_candidates`: the confirm checks of a step. -/
  maxCandidates : ℕ
  /-- `NnProblem::attack_batch`: the samples the memory holds. -/
  attackBatch : ℕ
  /-- The rounds of the deterministic mode (CORA.cpp's deadline at infinity). -/
  rounds : ℕ
  /-- `kAdamFloor` and `kPolishGate` as CORA.cpp evaluates them. -/
  adamFloor : 𝕋
  polishGate : 𝕋
  /-- `pow(0.9, s + 1)` and `pow(0.999, s + 1)` of the C library, step `s` of the polish. -/
  beta1Pow : List 𝕋
  beta2Pow : List 𝕋

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
