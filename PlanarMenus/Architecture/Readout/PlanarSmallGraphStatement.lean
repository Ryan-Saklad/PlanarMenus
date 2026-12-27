module

public import PlanarMenus.Architecture.Readout.PlanarMenuGeometryStatement
public import PlanarMenus.Architecture.Readout.PlanarArcVariationStatement

/-! # The design consisting of all pairs and triples

Index reports by their two endpoints. Multiple menus with the same
winner arc make the same contribution to the graph and to the uniform
error bounds.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open PlanarMenus.Foundations.Probability

noncomputable section

variable {I : Type*} (F : I → ℝ × ℝ) (root : RankingPair I)

/-- Endpoints of a strict winner event on a two- or three-item menu. -/
abbrev PlanarSmallIndex :=
  {ab : PlanarSector F root × PlanarSector F root //
    ∃ (S : Finset I) (i : I), (S.card = 2 ∨ S.card = 3) ∧ i ∈ S ∧
      planarSectorWins F root S i = sectorArc ab.1 ab.2}

/-- The graph of the scalar winner shares on all pairs and triples. -/
def planarSmallGraph : SimpleGraph (PlanarSector F root) :=
  sectorGraph (fun ab : PlanarSmallIndex F root => ab.1.1) (fun ab => ab.1.2)

variable [Fintype I] [DecidableEq I]

/-- Every binary and ternary winner share changes by at most the given
tolerance. -/
def SmallMenuErrorLE (p q : PlanarSector F root → ℝ) (ε : ℝ) : Prop :=
  ∀ S : Finset I, S.card = 2 ∨ S.card = 3 → ∀ i ∈ S,
    |eventMass p (planarSectorWins F root S i) -
      eventMass q (planarSectorWins F root S i)| ≤ ε

/-- Every winner share on every nonsingleton menu changes by at most
the given tolerance. -/
def AllMenuErrorLE (p q : PlanarSector F root → ℝ) (ε : ℝ) : Prop :=
  ∀ S : Set I, S.Nontrivial → ∀ i ∈ S,
    |eventMass p (planarSectorWins F root S i) -
      eventMass q (planarSectorWins F root S i)| ≤ ε

/-- Four steps suffice globally and three between consecutive boundary
rays. The uniform total-variation factor lies between the number of
comparison lines and three times that number. The error bound is sharp
at every tolerance, even if all larger menus are also observed. -/
def PlanarSmallAccuracy : Prop :=
  letI : Nonempty (PlanarSector F root) := ⟨planarRay F root root⟩
  let G := planarSmallGraph F root
  let m : ℝ := Fintype.card (PlanarLine F root)
  let C := sectorVariationFactor G
  G.Connected ∧ (∀ x y, G.dist x y ≤ 4) ∧ (∀ x, G.dist x (sectorNext x) ≤ 3) ∧
    m ≤ C ∧ C ≤ 3 * m ∧ ∀ ε : ℝ, 0 ≤ ε →
      (∀ p q, SmallMenuErrorLE F root p q ε ↔ AllMenuErrorLE F root p q ε) ∧
      IsGreatest {r : ℝ | ∃ p q : PlanarSector F root → ℝ,
        IsProbVec p ∧ IsProbVec q ∧ SmallMenuErrorLE F root p q ε ∧
          totalVariation p q = r} (min 1 (C * ε))

end

end PlanarMenus.Architecture.Readout
