module

public import PlanarMenus.Architecture.Readout.PlanarMenuGeometryStatement

/-! # From probability measures on directions to finite ranking laws

The random state takes values in the plane. Only almost-sure strictness
is assumed. No chosen representation of the direction law is part of
the observed data.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open MeasureTheory PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Choice

noncomputable section

variable {I Ω ι : Type*} [MeasurableSpace Ω]
  (F : I → ℝ × ℝ) (root : RankingPair I) (w : Ω → ℝ × ℝ)

/-- The probability of each complete realizable comparison pattern. -/
def planarSectorLaw (P : Measure Ω) (x : PlanarSector F root) : ℝ :=
  P.real {ω | PlanarRepresents F root x (w ω)}

/-- Agreement of every Boolean comparison pattern. Unrealizable patterns
are allowed, with probability zero under every strict ranking law. -/
def SamePlanarRankings (P Q : Measure Ω) : Prop :=
  ∀ b : RankingPair I → Bool,
    P.real {ω | ∀ e, ω ∈ planarBeats F w e ↔ b e = true} =
      Q.real {ω | ∀ e, ω ∈ planarBeats F w e ↔ b e = true}

/-- Identification over all probability measures on actual planar weights
giving ties probability zero, for selected scalar reports. -/
def ScalarPlanarIdentification (S : ι → Set I) (i : ι → I) : Prop :=
  ∀ (P Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    (∀ᵐ x ∂P, Function.Injective (planarScore F x)) →
    (∀ᵐ x ∂Q, Function.Injective (planarScore F x)) →
    (∀ k, P.real {x | StrictWinnerOn (S k) (planarScore F x) (i k)} =
      Q.real {x | StrictWinnerOn (S k) (planarScore F x) (i k)}) →
    SamePlanarRankings F id P Q

variable [Fintype I] [DecidableEq I]

/-- The finite vector is a probability law and all menu shares are its
event masses on the geometric winner sets. -/
def PlanarSectorLawBridge : Prop :=
  ∀ (P : Measure Ω) [IsProbabilityMeasure P],
    (∀ᵐ ω ∂P, Function.Injective (planarScore F (w ω))) →
    IsProbVec (planarSectorLaw F root w P) ∧
      ∀ S i, P.real {ω | StrictWinnerOn S (planarScore F (w ω)) i} =
        eventMass (planarSectorLaw F root w P) (planarSectorWins F root S i)

/-- Every vector of sector frequencies is realized by a probability
measure on actual weights, with no ties almost surely. -/
def RealizesPlanarLaws : Prop :=
  ∀ p : PlanarSector F root → ℝ, IsProbVec p →
    ∃ P : Measure (ℝ × ℝ), IsProbabilityMeasure P ∧
      (∀ᵐ x ∂P, Function.Injective (planarScore F x)) ∧ planarSectorLaw F root id P = p

/-- The endpoint test is exact for identification over distributions of
real weights, with arbitrary finite alternatives and selected reports. -/
def PlanarMeasureGraph (S : ι → Set I) (i : ι → I) : Prop :=
  ∃ a b : ι → PlanarSector F root,
    (∀ k, planarSectorWins F root (S k) (i k) = sectorArc (a k) (b k)) ∧
    (ScalarPlanarIdentification F S i ↔ (sectorGraph a b).Connected)

end

end PlanarMenus.Architecture.Readout
