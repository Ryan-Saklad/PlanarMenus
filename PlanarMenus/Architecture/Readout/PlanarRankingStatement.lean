module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open MeasureTheory

/-- The planar linear score of alternative `i` at latent state `w`. -/
def planarScore {I : Type*} (features : I → ℝ × ℝ) (w : ℝ × ℝ) (i : I) : ℝ :=
  (features i).1 * w.1 + (features i).2 * w.2

/-- Distinct ordered pairs of alternatives indexing strict order comparisons. -/
abbrev RankingPair (I : Type*) := {e : I × I // e.1 ≠ e.2}

/-- A binary menu is won by the first alternative of the ordered pair. -/
def planarBeats {I Ω : Type*} (features : I → ℝ × ℝ) (state : Ω → ℝ × ℝ)
    (e : RankingPair I) : Set Ω :=
  {x | planarScore features (state x) e.1.2 < planarScore features (state x) e.1.1}

/-- Agreement of the binary and ternary winner probabilities implies
agreement on every full Boolean pattern of comparisons. -/
def RankingLawIdentified {I Ω : Type*} [MeasurableSpace Ω]
    (wins : RankingPair I → Set Ω) (P Q : Measure Ω) : Prop :=
    (∀ e : RankingPair I, P.real (wins e) = Q.real (wins e)) →
    (∀ e f : RankingPair I, e.1.1 = f.1.1 →
      P.real (wins e ∩ wins f) = Q.real (wins e ∩ wins f)) →
    ∀ b : RankingPair I → Bool,
      P.real {x | ∀ e, x ∈ wins e ↔ b e = true} = Q.real {x | ∀ e, x ∈ wins e ↔ b e = true}

/-- For shared homogeneous planar features and almost-surely strict scores,
binary and ternary winner probabilities determine the complete ranking law.
A ternary winner event is the intersection of two comparisons with the same
first alternative. -/
def PlanarMenuIdentifiesRanking {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (features : I → ℝ × ℝ) (state : Ω → ℝ × ℝ) : Prop :=
  Measurable state → ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    (∀ᵐ x ∂P, Function.Injective (planarScore features (state x))) →
    (∀ᵐ x ∂Q, Function.Injective (planarScore features (state x))) →
    RankingLawIdentified (planarBeats features state) P Q

end PlanarMenus.Architecture.Readout
