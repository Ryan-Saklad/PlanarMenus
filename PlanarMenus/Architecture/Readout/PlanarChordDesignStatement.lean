module

public import PlanarMenus.Architecture.Readout.PlanarPerturbationStatement

/-! # Menu designs on a subset of the labelled points

The ambient angular arrangement can contain many more chords. During
induction it suffices to connect the oriented chords of the chosen subset.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

variable {I : Type*} (F : I → ℝ × ℝ)

/-- Every other selected point is strictly to the left of this directed
edge of the selected polygon. In a binary menu both orientations qualify. -/
def LeftMenuEdge (M : Finset I) (i j : I) : Prop :=
  i ∈ M ∧ j ∈ M ∧ i ≠ j ∧ ∀ k ∈ M, k ≠ i → k ≠ j → 0 < planarTurn F i j k

/-- A potential on the directed chords is preserved by the menu design
if it agrees on each successive pair of selected polygon edges. -/
def IsMenuPotential (D : Finset (Finset I)) (U : I → I → ℝ) : Prop :=
  ∀ M ∈ D, ∀ i j k, LeftMenuEdge F M i j → LeftMenuEdge F M j k → U i j = U j k

/-- A finite design connects all oriented chords on a set of labels if
every potential preserved by the design is constant on those chords. -/
def ConnectsChords (S : Finset I) (D : Finset (Finset I)) : Prop :=
  ∀ U, IsMenuPotential F D U → ∃ z, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → U i j = z

/-- The sharp worst-case cost suffices to connect every chord of the set,
using only pairs and triples from that set. -/
def PlanarChordDesign (S : Finset I) : Prop :=
  ∃ D : Finset (Finset I), D.card ≤ minimumWholeMenuCost S.card ∧
    (∀ M ∈ D, M ⊆ S ∧ (M.card = 2 ∨ M.card = 3)) ∧ ConnectsChords F S D

end PlanarMenus.Architecture.Readout
