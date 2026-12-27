module

public import PlanarMenus.Foundations.Probability.Coupling
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Reports from cyclically ordered ranking sectors

Each boundary labels the sector immediately following it. A report gives
the probability of the sectors traversed from its first endpoint up to its
second. Report labels may repeat, reverse a previous pair, or name empty arcs.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open PlanarMenus.Foundations.Probability

variable {ι α : Type*}

/-- Boundary pairs of the measured arcs, forgetting orientation, repetitions and loops. -/
def sectorGraph (a b : ι → α) : SimpleGraph α :=
  SimpleGraph.fromRel fun u v => ∃ i, a i = u ∧ b i = v

variable [LinearOrder α]

/-- Traverse the ordered list cyclically from `a` inclusive to `b` exclusive.
An arc from a boundary to itself is empty. -/
def sectorArc (a b : α) : Set α :=
  if a ≤ b then Set.Ico a b else Set.Ici a ∪ Set.Iio b

variable [Fintype α]

/-- Two laws giving the same selected arc probabilities must agree on every sector. -/
def ArcsIdentify (a b : ι → α) : Prop :=
  ∀ p q : α → ℝ, IsProbVec p → IsProbVec q →
    (∀ i, eventMass p (sectorArc (a i) (b i)) = eventMass q (sectorArc (a i) (b i))) → p = q

/-- Identification is equivalent to connectivity. Disconnection even admits
two laws with disjoint supports and the same report vector. -/
def SectorGraphCriterion (a b : ι → α) : Prop :=
  (ArcsIdentify a b ↔ (sectorGraph a b).Connected) ∧
  (¬ (sectorGraph a b).Connected → ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧
    (∀ x, p x = 0 ∨ q x = 0) ∧
    (∀ i, eventMass p (sectorArc (a i) (b i)) = eventMass q (sectorArc (a i) (b i))))

/-- Every finite identifying design contains an identifying subfamily with
exactly one fewer report than sectors. -/
def MinimalSectorDesign [Fintype ι] (a b : ι → α) : Prop :=
  ArcsIdentify a b →
    Fintype.card α ≤ Fintype.card ι + 1 ∧
    ∃ s : Finset ι, s.card + 1 = Fintype.card α ∧
      ArcsIdentify (fun i : s => a i) (fun i : s => b i)

/-- Every measured arc probability changes by at most `ε`. -/
def ArcErrorLE (a b : ι → α) (p q : α → ℝ) (ε : ℝ) : Prop :=
  ∀ i, |eventMass p (sectorArc (a i) (b i)) - eventMass q (sectorArc (a i) (b i))| ≤ ε

/-- For any target arc in a connected design, endpoint distance is the
sharp factor relating its probability error to the maximum report error.
The upper bound holds at every scale and equality holds for all sufficiently
small positive scales, even for two strictly positive laws. -/
def SharpSectorDistance (a b : ι → α) : Prop :=
  (sectorGraph a b).Connected → ∀ u v : α,
    (∀ (p q : α → ℝ) (ε : ℝ), IsProbVec p → IsProbVec q → ArcErrorLE a b p q ε →
      |eventMass p (sectorArc u v) - eventMass q (sectorArc u v)| ≤
        (sectorGraph a b).dist u v * ε) ∧
    (∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧ IsFullSupport p ∧ IsFullSupport q ∧
        ArcErrorLE a b p q ε ∧
        |eventMass p (sectorArc u v) - eventMass q (sectorArc u v)| =
          (sectorGraph a b).dist u v * ε)

end PlanarMenus.Architecture.Readout
