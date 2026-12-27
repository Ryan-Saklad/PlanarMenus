module

public import PlanarMenus.Architecture.Readout.PlanarArcStatement
public import PlanarMenus.Foundations.Sequence.QueryTreeLemmas

/-! # Information from scalar reports of sector probabilities

Costs count exact population probabilities observed, with repetitions.
The lower bound already holds for protocols required to distinguish only
strictly positive laws. The upper bound works for all laws.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Sequence Finset

noncomputable section

variable {ι α O : Type*} [Fintype α]

/-- The linear constraints on a change in the sector law. The extra
coordinate records the change in total mass. -/
def sectorMeasurements (events : ι → Set α) : (α → ℝ) →ₗ[ℝ] (Option ι → ℝ) where
  toFun p
    | none => ∑ x, p x
    | some i => eventMass p (events i)
  map_add' p q := by
    classical
    ext i
    cases i <;> simp [eventMass_eq_sum_filter, sum_add_distrib]
  map_smul' c p := by
    classical
    ext i
    cases i <;> simp [eventMass_eq_sum_filter, mul_sum]

/-- The output separates all strictly positive probability vectors. -/
def SeparatesInterior (observe : (α → ℝ) → O) : Prop :=
  ∀ p q, IsProbVec p → IsFullSupport p → IsProbVec q → IsFullSupport q →
    observe p = observe q → p = q

variable [LinearOrder α]

/-- Component count equals one plus the number of unmeasured linear
degrees of freedom after imposing the total mass constraint. -/
def SectorNullity (a b : ι → α) : Prop :=
  Module.finrank ℝ (sectorMeasurements (fun i => sectorArc (a i) (b i))).ker + 1 =
    Nat.card (sectorGraph a b).ConnectedComponent

/-- Exact scalar population reports at the selected boundary pairs. -/
def sectorAnswers (a b : ι → α) (p : α → ℝ) (i : ι) : ℝ :=
  eventMass p (sectorArc (a i) (b i))

/-- On every strictly positive input, the strategy must request at least
one fewer probability than there are sectors. -/
def AdaptiveSectorLower (a b : ι → α) (t : QueryTree ι ℝ O) : Prop :=
  SeparatesInterior (fun p => t.run (sectorAnswers a b p)) →
    ∀ p, IsProbVec p → IsFullSupport p →
      Fintype.card α ≤ t.depth (sectorAnswers a b p) + 1

/-- A connected report family has a fixed query list of optimal length
that identifies even laws with zero coordinates. -/
def FixedSectorUpper (a b : ι → α) : Prop :=
  (sectorGraph a b).Connected → ∃ qs : List ι, qs.length + 1 = Fintype.card α ∧
    ∀ p q, IsProbVec p → IsProbVec q →
      (QueryTree.askList qs).run (sectorAnswers a b p) =
        (QueryTree.askList qs).run (sectorAnswers a b q) → p = q

end

end PlanarMenus.Architecture.Readout
