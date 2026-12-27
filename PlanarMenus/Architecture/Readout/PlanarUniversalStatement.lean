module

public import PlanarMenus.Architecture.Readout.PlanarChordDesignStatement

/-! # Small menus fixed independently of the locations

A connected covering of unordered pairs by triples gives a connected
graph on pairs. Each triple supplies the clique on its three pairs.
The binary menus themselves do not connect distinct unordered pairs.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset

variable {I : Type*} [DecidableEq I]

/-- A two-element menu, with no designated winner or orientation. -/
abbrev MenuPair (I : Type*) := { p : Finset I // p.card = 2 }

/-- The triple subfamily of a menu design. -/
def menuTriples (D : Finset (Finset I)) : Finset (Finset I) :=
  D.filter fun M => M.card = 3

/-- All pairs must themselves be among the questions. -/
def AllPairMenus (D : Finset (Finset I)) : Prop :=
  ∀ i j, i ≠ j → ({i, j} : Finset I) ∈ D

variable [Fintype I]

/-- All pair vertices covered by one menu. -/
def menuPairBlock (M : Finset I) : Finset (MenuPair I) :=
  univ.filter fun p => p.val ⊆ M

/-- Triangles connected by shared pairs give paths between the pairs. -/
def menuPairGraph (D : Finset (Finset I)) : SimpleGraph (MenuPair I) :=
  sectorCliqueGraph (fun M : ↥(menuTriples D) => menuPairBlock M.val)

variable {n : ℕ}

/-- A design fixed before the locations are known identifies every
strict ranking law once the analyst is given those locations. -/
def UniversalPlanarMenus (D : Finset (Finset (Fin n))) : Prop :=
  ∀ F : Fin n → ℝ × ℝ, ∀ root : RankingPair (Fin n), Function.Injective F →
    IdentifyingPlanarMenus F root D

/-- Among designs consisting of pairs and triples, a list works for
all geometries precisely when it asks every pair and its triples
give a connected covering of the pairs. -/
def UniversalPlanarCriterion (D : Finset (Finset (Fin n))) : Prop :=
  UniversalPlanarMenus D ↔ AllPairMenus D ∧ (menuPairGraph D).Connected

end PlanarMenus.Architecture.Readout
