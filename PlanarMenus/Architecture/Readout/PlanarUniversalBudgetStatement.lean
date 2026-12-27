module

public import PlanarMenus.Architecture.Readout.PlanarUniversalStatement

/-! # Exact cost of a configuration-independent menu design

For each unordered pair one binary question is mandatory. The additional
number of triples is the connected covering number for pairs.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

/-- Cost of the binary questions plus a minimum connected covering.
For positive `B`, `B / 2` is the ceiling of `(B - 1) / 2`. -/
def universalMenuCost (n : ℕ) : ℕ :=
  n.choose 2 + n.choose 2 / 2

/-- The connected covering count of Chappelon, Knauer, Montejano
and Ramírez Alfonsín, Theorem 3.2, expressed on the graph of pairs.
With two labels the single pair already forms a connected graph. -/
def MenuPairCoverBudget (I : Type*) [DecidableEq I] [Fintype I] : Prop :=
  (∀ D : Finset (Finset I), (menuPairGraph D).Connected →
    (Fintype.card I).choose 2 / 2 ≤ (menuTriples D).card) ∧
  ∃ D : Finset (Finset I), (∀ M ∈ D, M.card = 3) ∧
    (menuPairGraph D).Connected ∧ D.card = (Fintype.card I).choose 2 / 2

/-- Minimum total number of pair and triple menus that identify the
ranking law uniformly over known planar configurations. -/
def UniversalPlanarBudget (n : ℕ) : Prop :=
  (∀ D : Finset (Finset (Fin n)), (∀ M ∈ D, M.card = 2 ∨ M.card = 3) →
    UniversalPlanarMenus D → universalMenuCost n ≤ D.card) ∧
  ∃ D : Finset (Finset (Fin n)), (∀ M ∈ D, M.card = 2 ∨ M.card = 3) ∧
    UniversalPlanarMenus D ∧ D.card = universalMenuCost n

end PlanarMenus.Architecture.Readout
