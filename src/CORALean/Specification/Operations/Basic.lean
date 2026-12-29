module

@[expose] public section

/-!
# `Specification/Operations`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean

variable {σ : Type}


-- =================================  `Specification.addList`  ================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `@specification/add.m` on lists: the specifications of both. -/
def Specification.addList (first second : List σ) : List σ := first ++ second


-- ===============================  `Specification.isemptyList`  ================================ --
-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `@specification/isempty.m` on a list: whether it has no member. -/
def Specification.isemptyList (first : List σ) : Bool := first.isEmpty


-- ================================  `Specification.splitLogic`  ================================ --
-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `@specification/splitLogic.m`: the specifications of sets, and those of logic. -/
def Specification.splitLogic (isLogic : σ → Bool) (first : List σ) : List σ × List σ :=
  (first.filter fun s => !isLogic s, first.filter isLogic)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
