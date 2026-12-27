module

public import PlanarMenus.Architecture.Readout.PlanarWholeMenuStatement

/-! # An explicit whole-menu design

Use all adjacent pairs. Pair each gap `d` with `n - 1 - d` by completing
them with a unit edge to a triangle. For an odd polygon the self-paired
gap needs only half the starts rounded up. Menus are collected in a
finite set, so the small polygons automatically discard repetitions.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset
open scoped Fin.CommRing

variable {n : ℕ} [NeZero n] {α : Type*}

/-- A binary menu along one polygon edge. -/
def adjacentMenu (x : Fin n) : Finset (Fin n) := {x, x + 1}

/-- A triangle with successive gaps `d`, `n - 1 - d` and `1` for
`1 ≤ d ≤ n - 2`. -/
def gapTriangle (x : Fin n) (d : ℕ) : Finset (Fin n) := {x, x + (d : Fin n), x - 1}

/-- Take all rotations of each triangle with a smaller gap first and
just the first `n / 2 + 1` starts for the self-paired gap when it exists. -/
def cyclicMenuDesign (n : ℕ) [NeZero n] : Finset (Finset (Fin n)) :=
  univ.image (adjacentMenu (n := n)) ∪
    univ.image (fun p : Fin n × Fin ((n - 2) / 2) => gapTriangle p.1 (p.2.val + 1)) ∪
    (range (if n % 2 = 1 then n / 2 + 1 else 0)).image
      (fun i : ℕ => gapTriangle (i : Fin n) (n / 2))

/-- The explicit family meets the lower bound with pairs and triples
alone, and its actual winner arcs connect all the boundaries. -/
def WholeMenuAttainment (label : GapRay n ≃ α) : Prop :=
  (cyclicMenuDesign n).card = minimumWholeMenuCost n ∧
  (∀ M ∈ cyclicMenuDesign n, M.card = 2 ∨ M.card = 3) ∧
  (menuSectorGraph label (fun i : ↥(cyclicMenuDesign n) => i.val)).Connected

end PlanarMenus.Architecture.Readout
