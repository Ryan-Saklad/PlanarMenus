module

public import PlanarMenus.Architecture.Readout.PlanarSectorLawStatement
public import PlanarMenus.Architecture.Readout.PlanarPerturbationStatement

/-! # Fixed small-menu experiments on measurable planar populations -/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open MeasureTheory PlanarMenus.Foundations.Choice

universe u

variable {n : ℕ} (F : Fin n → ℝ × ℝ)

/-- A fixed list determines every ranking frequency from winner shares
for all measurable state maps with almost surely strict scores. -/
def IdentifiesMeasuredRankings (D : Finset (Finset (Fin n))) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (w : Ω → ℝ × ℝ), Measurable w →
    ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      (∀ᵐ ω ∂P, Function.Injective (planarScore F (w ω))) →
      (∀ᵐ ω ∂Q, Function.Injective (planarScore F (w ω))) →
      (∀ M ∈ D, ∀ i, P.real {ω | StrictWinnerOn M (planarScore F (w ω)) i} =
        Q.real {ω | StrictWinnerOn M (planarScore F (w ω)) i}) →
      SamePlanarRankings F w P Q

/-- The design depends only on the known locations. The number of menus
is bounded by the cost of the worst convex configuration. -/
def MeasuredPlanarMenuUpper : Prop :=
  ∃ D : Finset (Finset (Fin n)), D.card ≤ minimumWholeMenuCost n ∧
    (∀ M ∈ D, M.card = 2 ∨ M.card = 3) ∧ IdentifiesMeasuredRankings.{u} F D

end PlanarMenus.Architecture.Readout
