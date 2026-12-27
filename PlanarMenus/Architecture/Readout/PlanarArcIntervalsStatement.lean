module

public import PlanarMenus.Architecture.Readout.PlanarMenuGeometryStatement
public import PlanarMenus.Foundations.Sequence.WeightedWalk
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-! # Incomplete and imprecise tables of arc probabilities

The supplied intervals may overlap, repeat an arc, or be inconsistent.
Bounds on nonnegativity are imposed for every arc, including single sectors.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Sequence

noncomputable section

variable {α ι : Type*} [LinearOrder α]

/-- Whether the arc crosses the cut in the cyclic order. -/
def sectorWrap (u v : α) : ℝ := if u ≤ v then 0 else 1

variable (a b : ι → α) (lo hi : ι → ℝ)

/-- A sector law satisfying every supplied interval. -/
def FitsArcIntervals [Fintype α] (p : α → ℝ) : Prop :=
  IsProbVec p ∧ ∀ i, eventMass p (sectorArc (a i) (b i)) ∈ Set.Icc (lo i) (hi i)

variable [Fintype ι]

/-- The tightest direct bound on the increase from one boundary to
another. Nonnegativity of the reverse arc gives the default upper bound.
Reports with these endpoints give additional upper bounds in either order. -/
def sectorIntervalCost (u v : α) : ℝ :=
  (univ : Finset (Option (ι ⊕ ι))).inf' univ_nonempty (fun
    | none => sectorWrap v u
    | some (.inl i) =>
      if a i = u ∧ b i = v then hi i - sectorWrap u v else sectorWrap v u
    | some (.inr i) =>
      if b i = u ∧ a i = v then sectorWrap v u - lo i else sectorWrap v u)

/-- Empty arcs must permit zero. Every closed walk of at most one step
per boundary must have nonnegative total cost. -/
def ArcIntervalsConsistent [Fintype α] : Prop :=
  (∀ i, a i = b i → 0 ∈ Set.Icc (lo i) (hi i)) ∧
    ∀ (u : α) (p : (⊤ : SimpleGraph α).Walk u u), p.length ≤ Fintype.card α →
      0 ≤ orientedWalkCost (sectorIntervalCost a b lo hi) p

/-- The table is feasible exactly when the finite checks pass.
When feasible, both ends and every intermediate point of the directed
distance interval are realized by some probability law. -/
def SectorIntervalCriterion [Fintype α] : Prop :=
  let D := orientedWalkDist (⊤ : SimpleGraph α) (sectorIntervalCost a b lo hi)
  ((∃ p, FitsArcIntervals a b lo hi p) ↔ ArcIntervalsConsistent a b lo hi) ∧
    (ArcIntervalsConsistent a b lo hi → ∀ (u v : α) (t : ℝ),
      (∃ p, FitsArcIntervals a b lo hi p ∧ eventMass p (sectorArc u v) = t) ↔
        t ∈ Set.Icc (sectorWrap u v - D v u) (sectorWrap u v + D u v))

/-- The same test for actual winner events on planar sectors, allowing
the requested target arc to be absent from the table. -/
def PlanarIntervalCriterion {I : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ × ℝ)
    (root : RankingPair I) (S : ι → Set I) (i : ι → I) (lo hi : ι → ℝ) : Prop :=
  let fits := fun p : PlanarSector F root → ℝ => IsProbVec p ∧ ∀ k,
    eventMass p (planarSectorWins F root (S k) (i k)) ∈ Set.Icc (lo k) (hi k)
  ∃ a b : ι → PlanarSector F root,
    (∀ k, planarSectorWins F root (S k) (i k) = sectorArc (a k) (b k)) ∧
      ((∃ p, fits p) ↔ ArcIntervalsConsistent a b lo hi) ∧
      (ArcIntervalsConsistent a b lo hi → ∀ u v t,
        (∃ p, fits p ∧ eventMass p (sectorArc u v) = t) ↔
          let D := orientedWalkDist (⊤ : SimpleGraph (PlanarSector F root))
            (sectorIntervalCost a b lo hi)
          t ∈ Set.Icc (sectorWrap u v - D v u) (sectorWrap u v + D u v))

end

end PlanarMenus.Architecture.Readout
