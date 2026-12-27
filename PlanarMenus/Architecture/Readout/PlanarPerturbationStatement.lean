module

public import PlanarMenus.Architecture.Readout.PlanarConvexMenuStatement

/-! # Passing a menu design from a generic configuration to a special one -/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open PlanarMenus.Foundations.Probability

noncomputable section

variable {n : ℕ} [NeZero n] (F : Fin n → ℝ × ℝ) (root : RankingPair (Fin n))

/-- A comparison-preserving injection into the sectors of a configuration
with only distinct chord directions. -/
def PlanarRankingExtension : Prop :=
  ∃ G : Fin n → ℝ × ℝ, Function.Injective G ∧ NoParallelChords G ∧
    ∃ g : PlanarSector F root → PlanarSector G root, Function.Injective g ∧
      ∀ x e, x ∈ rayHalf (planarRay F root e) ↔ g x ∈ rayHalf (planarRay G root e)

/-- All complete vectors of shares in a specified design identify every
probability vector on the realized sectors. -/
def IdentifyingPlanarMenus (D : Finset (Finset (Fin n))) : Prop :=
  ∀ p q, IsProbVec p → IsProbVec q →
    planarWholeAnswers F root (fun i : D => i.val) p =
      planarWholeAnswers F root (fun i : D => i.val) q → p = q

/-- An identifying design on pairs and triples whose cost is at most
the sharp convex bound for the number of labels. -/
def PlanarMenuUpper : Prop :=
  ∃ D : Finset (Finset (Fin n)), D.card ≤ minimumWholeMenuCost n ∧
    (∀ M ∈ D, M.card = 2 ∨ M.card = 3) ∧ IdentifyingPlanarMenus F root D

/-- The construction for generic configurations suffices to upper-bound
the cost of a design for every configuration of distinct points. -/
def PlanarMenuTransfer : Prop :=
  (∀ G : Fin n → ℝ × ℝ, Function.Injective G → NoParallelChords G →
    PlanarMenuUpper G root) → PlanarMenuUpper F root

end

end PlanarMenus.Architecture.Readout
