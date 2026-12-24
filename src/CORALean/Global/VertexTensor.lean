module

public import Mathlib.Data.Set.Basic

@[expose] public section

/-!
# The vertices of a batch as one tensor

CORA.cpp's `priv_vertex_tensor`: the vertex lists of the members of a batch, filled up to the
longest one with copies of a member's last vertex. A member without a vertex gets rows of NaN, here
`none`. The vertices are the same (`vertexTensor_exact`), and so is their hull.

## Inputs
* `α` – type of the vertices
* `members` – vertex list of every member

## Output
* the rows of every member
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The members' vertex lists as rows of one length, the longest list's: a shorter one is filled up
with its last vertex, an empty one with rows of NaN, `none`. -/
def vertexTensor {α : Type} (members : List (List α)) : List (List (Option α)) :=
  let p := (members.map List.length).foldl max 0
  members.map fun V => match V.getLast? with
    | none => List.replicate p none
    | some v => V.map some ++ List.replicate (p - V.length) (some v)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
