module

public import PlanarMenus.Architecture.Readout.PlanarArcStatement
public import PlanarMenus.Architecture.Readout.PlanarRankingStatement
public import PlanarMenus.Foundations.Choice.Winners
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot

/-! # Ranking sectors for a homogeneous planar score

The cut at infinity is a specified pair's line of indifference. The two
halves of the oriented circle use the same order of finite projective cuts.
A sector is labelled by the boundary immediately preceding it.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open PlanarMenus.Foundations.Choice PlanarMenus.Foundations.Probability

noncomputable section

variable {I α ι : Type*}

/-- Opposite boundary on the same comparison line. -/
def oppositeRay (r : Bool ×ₗ α) : Bool ×ₗ α :=
  toLex (!(ofLex r).1, (ofLex r).2)

/-- The half-circle on which the comparison starting at this ray holds. -/
def rayHalf [LinearOrder α] (r : Bool ×ₗ α) : Set (Bool ×ₗ α) :=
  sectorArc r (oppositeRay r)

variable (F : I → ℝ × ℝ) (root : RankingPair I)

/-- The chord giving the score of the first alternative minus the second. -/
def rankingDelta (e : RankingPair I) : ℝ × ℝ := F e.1.1 - F e.1.2

/-- Dot product with the normal to the reference tie line. -/
def planarOffset (e : RankingPair I) : ℝ :=
  (rankingDelta F root).1 * (rankingDelta F e).1 +
    (rankingDelta F root).2 * (rankingDelta F e).2

/-- Signed area of the reference chord and the indicated chord. -/
def planarSlope (e : RankingPair I) : ℝ :=
  (rankingDelta F root).1 * (rankingDelta F e).2 -
    (rankingDelta F root).2 * (rankingDelta F e).1

/-- Projective coordinate of a comparison tie line. The reference line
and all chords parallel to the reference chord receive the bottom value. -/
def planarCut (e : RankingPair I) : WithBot ℝ :=
  if planarSlope F root e = 0 then ⊥
  else ↑(-planarOffset F root e / planarSlope F root e)

/-- Distinct comparison tie lines in the projective chart. -/
abbrev PlanarLine := Set.range (planarCut F root)

/-- The two successive passes through the ordered tie lines. -/
abbrev PlanarSector := Bool ×ₗ PlanarLine F root

/-- Boundary where the first alternative begins to beat the second. -/
def planarRay (e : RankingPair I) : PlanarSector F root :=
  toLex (decide (if planarSlope F root e = 0 then planarOffset F root e < 0
          else planarSlope F root e < 0), ⟨planarCut F root e, e, rfl⟩)

/-- The comparison pattern at the specified sector agrees with the scores. -/
def PlanarRepresents (x : PlanarSector F root) (w : ℝ × ℝ) : Prop :=
  ∀ e, w ∈ planarBeats F id e ↔ x ∈ rayHalf (planarRay F root e)

/-- Every strict direction gives a unique sector, and every sector has a
strict realization. Two chords give the same cut exactly when parallel. -/
def PlanarSectorRealization : Prop :=
  (∀ e f, planarCut F root e = planarCut F root f ↔ planarSlope F e f = 0) ∧
  (∀ w, Function.Injective (planarScore F w) →
    ∃! x, PlanarRepresents F root x w) ∧
  (∀ x, ∃ w, Function.Injective (planarScore F w) ∧ PlanarRepresents F root x w)

/-- Sectors where the specified alternative strictly wins the menu. -/
def planarSectorWins (S : Set I) (i : I) : Set (PlanarSector F root) :=
  {x | i ∈ S ∧ ∀ j ∈ S, ∀ h : j ≠ i,
    x ∈ rayHalf (planarRay F root ⟨(i, j), h.symm⟩)}

/-- Each nonempty winner event on a nonsingleton menu reduces to one or
two comparisons from that menu. The endpoints are the start of the first
comparison and the end of the second. -/
def PlanarWinnerReduction : Prop :=
  ∀ (S : Set I) (i : I), S.Nontrivial → (planarSectorWins F root S i).Nonempty →
    ∃ (j k : I) (hj : j ≠ i) (hk : k ≠ i), j ∈ S ∧ k ∈ S ∧
      planarSectorWins F root S i = planarSectorWins F root {i, j, k} i ∧
      planarSectorWins F root S i =
        sectorArc (planarRay F root ⟨(i, j), hj.symm⟩)
          (oppositeRay (planarRay F root ⟨(i, k), hk.symm⟩))

variable [Fintype I] [DecidableEq I]

/-- For arbitrary scalar menu reports, the exact identification test is
connectivity of their endpoint graph on the realized ranking sectors. -/
def PlanarReportCriterion (S : ι → Set I) (i : ι → I) : Prop :=
  ∃ a b : ι → PlanarSector F root,
    (∀ k, planarSectorWins F root (S k) (i k) = sectorArc (a k) (b k)) ∧
    ((∀ p q : PlanarSector F root → ℝ, IsProbVec p → IsProbVec q →
      (∀ k, eventMass p (planarSectorWins F root (S k) (i k)) =
            eventMass q (planarSectorWins F root (S k) (i k))) → p = q) ↔
            (sectorGraph a b).Connected)

end

end PlanarMenus.Architecture.Readout
