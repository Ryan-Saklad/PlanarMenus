module

public import PlanarMenus.Architecture.Readout.PlanarArcStatement
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Error in the entire distribution of ranking sectors

The cyclic order fixes which sector differences enter total variation.
The observation graph determines which potential differences are bounded.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset PlanarMenus.Foundations.Probability

noncomputable section

variable {α ι : Type*} [LinearOrder α] [Fintype α]

/-- Index a finite linearly ordered set of boundaries from zero. -/
def sectorRank (α : Type*) [LinearOrder α] [Fintype α] : α ≃o Fin (Fintype.card α) :=
  (monoEquivOfFin α rfl).symm

/-- The next boundary in cyclic order. -/
def sectorNext (x : α) : α :=
  (sectorRank α).symm (finRotate _ (sectorRank α x))

/-- Half the variation around the cycle of sectors. -/
def sectorOscillation (f : α → ℝ) : ℝ :=
  (∑ x, |f x - f (sectorNext x)|) / 2

variable [Nonempty α]

/-- Real potentials with one unit of slack per edge, anchored at zero
at the first boundary to remove the common additive constant. -/
def sectorPotentials (G : SimpleGraph α) : Set (α → ℝ) :=
  {f | f (univ.min' univ_nonempty) = 0 ∧ ∀ x y, G.Adj x y → |f x - f y| ≤ 1}

/-- The sharp small-error factor for a connected observation graph. -/
def sectorVariationFactor (G : SimpleGraph α) : ℝ :=
  sSup (sectorOscillation '' sectorPotentials G)

/-- The greatest possible total variation at each allowed error equals
the linear bound clipped at one. For even sector counts the alternating
potential gives a universal lower bound on the sharp factor. -/
def SectorVariationModulus (a b : ι → α) : Prop :=
  let G := sectorGraph a b
  let C := sectorVariationFactor G
  G.Connected →
    IsGreatest (sectorOscillation '' sectorPotentials G) C ∧
    (Even (Fintype.card α) → (Fintype.card α : ℝ) / 2 ≤ C) ∧
    C ≤ (∑ x, (G.dist x (sectorNext x) : ℝ)) / 2 ∧
    ∀ ε : ℝ, 0 ≤ ε →
      IsGreatest {r : ℝ | ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧
        ArcErrorLE a b p q ε ∧ totalVariation p q = r} (min 1 (C * ε))

end

end PlanarMenus.Architecture.Readout
