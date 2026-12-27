module

public import PlanarMenus.Architecture.Readout.PlanarArcInformationStatement
public import Mathlib.Data.ZMod.Defs

/-! # Whole menus in the cyclic model of a convex polygon

Vertices of the polygon are numbered modulo `n`. Each directed segment
between different vertices has its own sector boundary. The winner arc
at one item lies between the boundaries for the incoming and outgoing
edges of the selected polygon. A single question gives all these shares.

The boundary labels may be in any linear order. Which label corresponds
to a given geometric direction is a separate question.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open scoped Fin.CommRing
open Finset PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Sequence

noncomputable section

variable {ι α : Type*} {n : ℕ}

/-- Place a clique on each set of observed sector boundaries. -/
def sectorCliqueGraph (S : ι → Finset α) : SimpleGraph α :=
  SimpleGraph.fromRel fun x y => ∃ i, x ∈ S i ∧ y ∈ S i

/-- With positive integer weights, connecting all boundaries requires at
least the total weight of the vertices plus a unit per additional set. -/
def WeightedSectorBudget [Fintype ι] [Fintype α] (S : ι → Finset α)
    (weight : α → ℕ) (budget : ℕ) : Prop :=
  (∀ x, 0 < weight x) → (∀ i, ∑ x ∈ S i, weight x ≤ budget) →
    (sectorCliqueGraph S).Connected →
      ∑ x, weight x ≤ (budget - 1) * Fintype.card ι + 1

/-- A directed segment, indexed by its start and its positive cyclic gap
minus one. Distinct segments correspond to distinct boundary rays. -/
abbrev GapRay (n : ℕ) := Fin n × Fin (n - 1)

/-- First endpoint of the directed segment. -/
def GapRay.start (e : GapRay n) : Fin n := e.1

/-- Number of unit steps from the first endpoint to the second. -/
def GapRay.gap (e : GapRay n) : ℕ := e.2.val + 1

/-- Second endpoint, with addition modulo the polygon size. -/
def GapRay.finish [NeZero n] (e : GapRay n) : Fin n := e.start + (e.gap : Fin n)

/-- The sharp cost for the cyclic model with at least two vertices. -/
def minimumWholeMenuCost (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n = 2 then 1 else if n = 3 then 4 else (n * n + 1) / 2

/-- The exact integer lower bound obtained by weighting all directed
segments by their forward gaps. -/
def GapCount [Fintype ι] (S : ι → Finset (GapRay n)) : Prop :=
  (∀ i, ∑ e ∈ S i, e.gap ≤ n) → (sectorCliqueGraph S).Connected →
    n * n * (n - 1) ≤ 2 * ((n - 1) * Fintype.card ι + 1) ∧
    minimumWholeMenuCost n ≤ Fintype.card ι

variable [NeZero n]

/-- Edges between consecutive items of a menu in the polygon order.
The empty menu and singletons have no such edges. -/
def gapRays (M : Finset (Fin n)) : Finset (GapRay n) := by
  classical
  exact univ.filter fun e => e.start ∈ M ∧ e.finish ∈ M ∧
    ∀ t : ℕ, 0 < t → t < e.gap → e.start + (t : Fin n) ∉ M

/-- A pair of consecutive directed edges of this menu, meeting at the
item whose strict winner probability they delimit. -/
abbrev GapArc (M : Finset (Fin n)) :=
  {e : GapRay n × GapRay n // e.1 ∈ gapRays M ∧ e.2 ∈ gapRays M ∧ e.1.finish = e.2.start}

/-- The first boundary of each winner arc, indexed by menu and edge pair. -/
def menuArcStart (label : GapRay n ≃ α) (menu : ι → Finset (Fin n))
    (j : Σ i, GapArc (menu i)) : α := label j.2.val.1

/-- The second boundary of each winner arc. -/
def menuArcEnd (label : GapRay n ≃ α) (menu : ι → Finset (Fin n))
    (j : Σ i, GapArc (menu i)) : α := label j.2.val.2

/-- One graph edge for each winner arc of every selected menu. -/
def menuSectorGraph (label : GapRay n ≃ α) (menu : ι → Finset (Fin n)) : SimpleGraph α :=
  sectorGraph (menuArcStart label menu) (menuArcEnd label menu)

/-- Any connected family of whole menus meets the cyclic lower bound. -/
def WholeMenuLower [Fintype ι] (label : GapRay n ≃ α) (menu : ι → Finset (Fin n)) : Prop :=
  (menuSectorGraph label menu).Connected → minimumWholeMenuCost n ≤ Fintype.card ι

variable [LinearOrder α] [Fintype α] {A O : Type*}

/-- A query returns no more information than the winner probabilities
on the selected menu. Answers may bundle and reformat those shares. -/
def DeterminedByMenuShares (label : GapRay n ≃ α) (menu : ι → Finset (Fin n))
    (answer : (α → ℝ) → ι → A) : Prop :=
  ∀ p q i, IsProbVec p → IsProbVec q →
    (∀ e : GapArc (menu i),
      eventMass p (sectorArc (label e.val.1) (label e.val.2)) =
      eventMass q (sectorArc (label e.val.1) (label e.val.2))) → answer p i = answer q i

/-- Every strictly positive input requires the same minimum number of
whole menus, even if the choice of each menu depends on previous answers. -/
def AdaptiveWholeMenuLower (label : GapRay n ≃ α) (menu : ι → Finset (Fin n))
    (answer : (α → ℝ) → ι → A) (t : QueryTree ι A O) : Prop :=
  DeterminedByMenuShares label menu answer →
    SeparatesInterior (fun p => t.run (answer p)) →
    ∀ p, IsProbVec p → IsFullSupport p → minimumWholeMenuCost n ≤ t.depth (answer p)

end

end PlanarMenus.Architecture.Readout
