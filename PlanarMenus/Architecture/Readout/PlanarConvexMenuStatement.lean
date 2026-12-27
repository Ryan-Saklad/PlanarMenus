module

public import PlanarMenus.Architecture.Readout.PlanarMenuGeometryStatement
public import PlanarMenus.Architecture.Readout.PlanarWholeMenuStatement

/-! # Winner arcs for labelled points in convex position

Counterclockwise order is a strict signed-area test on triples. The
no-parallel condition ensures every directed chord has a distinct ray.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open scoped Fin.CommRing
open PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Sequence

noncomputable section

variable {I ι O : Type*} {n : ℕ}

/-- Distinct undirected chords have distinct lines of indifference. -/
def NoParallelChords (F : I → ℝ × ℝ) : Prop :=
  ∀ e f, planarSlope F e f = 0 → e = f ∨ e.1 = (f.1.2, f.1.1)

/-- Twice the signed area of a triangle. -/
def planarTurn (F : I → ℝ × ℝ) (a b c : I) : ℝ :=
  ((F b).1 - (F a).1) * ((F c).2 - (F a).2) -
    ((F b).2 - (F a).2) * ((F c).1 - (F a).1)

variable [NeZero n] (F : Fin n → ℝ × ℝ) (root : RankingPair (Fin n))

/-- The labels are in strict counterclockwise convex position. -/
def CyclicConvexPoints : Prop :=
  ∀ a b c, 0 < (b - a).val → (b - a).val < (c - a).val → 0 < planarTurn F a b c

/-- Each directed chord labels a distinct oriented boundary and the
winner at a menu vertex occupies exactly the arc between its incident
menu edges. The same labelling works for every menu. -/
def ConvexPlanarArcs : Prop :=
  ∃ label : GapRay n ≃ PlanarSector F root,
    ∀ (M : Finset (Fin n)) (e : GapArc M), planarSectorWins F root M e.val.1.finish =
      sectorArc (label e.val.1) (label e.val.2)

/-- The full vector of shares on a menu, computed from a sector law. -/
def planarWholeAnswers (menu : ι → Finset (Fin n)) (p : PlanarSector F root → ℝ)
    (i : ι) (k : Fin n) : ℝ :=
  eventMass p (planarSectorWins F root (menu i) k)

/-- For known features in strict convex position with no parallel chords,
any adaptive strategy identifying strictly positive sector laws uses at
least the sharp cyclic menu count on every such law. -/
def ConvexPlanarMenuLower (menu : ι → Finset (Fin n))
    (t : QueryTree ι (Fin n → ℝ) O) : Prop :=
  SeparatesInterior (fun p => t.run (planarWholeAnswers F root menu p)) →
    ∀ p, IsProbVec p → IsFullSupport p →
      minimumWholeMenuCost n ≤ t.depth (planarWholeAnswers F root menu p)

end

end PlanarMenus.Architecture.Readout
