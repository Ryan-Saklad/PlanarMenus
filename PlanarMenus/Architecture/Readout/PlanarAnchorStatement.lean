module

public import PlanarMenus.Architecture.Readout.PlanarMenuGeometryStatement
public import Mathlib.Data.Fintype.Sum

/-! # Scalar menu design with a prescribed anchor

The reference pair is chosen with the anchor first. This fixes a
coordinate cut and involves no constraint on the point configuration.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

noncomputable section

variable {I : Type*} (F : I → ℝ × ℝ) (root : RankingPair I)

/-- The reference comparison line. -/
def basePlanarLine : PlanarLine F root := ⟨_, root, rfl⟩

/-- One binary report per line and one ternary report per nonreference
line. The latter reports must all use the first member of the reference pair. -/
abbrev PlanarAnchorIndex := PlanarLine F root ⊕ {L : PlanarLine F root // L ≠ basePlanarLine F root}

/-- An arc representing a strict winner on a three-element menu
containing the prescribed anchor. -/
def AnchoredWinnerArc (a b : PlanarSector F root) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ root.1.1 ∈ ({i, j, k} : Set I) ∧
    planarSectorWins F root {i, j, k} i = sectorArc a b

/-- The minimum scalar count is attained by a fixed list of actual binary
and anchor-containing ternary winner probabilities. -/
def PlanarAnchorDesign [Fintype I] [DecidableEq I] : Prop :=
  Fintype.card (PlanarAnchorIndex F root) + 1 = Fintype.card (PlanarSector F root) ∧
    ∃ a b : PlanarAnchorIndex F root → PlanarSector F root,
      (∀ L, ∃ i j, i ≠ j ∧ planarSectorWins F root {i, j} i =
        sectorArc (a (.inl L)) (b (.inl L))) ∧
      (∀ L, AnchoredWinnerArc F root (a (.inr L)) (b (.inr L))) ∧
      ArcsIdentify a b

/-- The minimum number of reports can be attained with an endpoint
 graph of bounded diameter for every prescribed anchor. -/
def PlanarAnchorAccuracy [Fintype I] [DecidableEq I] : Prop :=
  Fintype.card (PlanarAnchorIndex F root) + 1 = Fintype.card (PlanarSector F root) ∧
    ∃ a b : PlanarAnchorIndex F root → PlanarSector F root,
      (∀ L, ∃ i j, i ≠ j ∧ planarSectorWins F root {i, j} i =
        sectorArc (a (.inl L)) (b (.inl L))) ∧
      (∀ L, AnchoredWinnerArc F root (a (.inr L)) (b (.inr L))) ∧
      (sectorGraph a b).Connected ∧ ∀ r s, (sectorGraph a b).dist r s ≤ 9

end

end PlanarMenus.Architecture.Readout
