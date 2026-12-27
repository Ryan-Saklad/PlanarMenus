module

public import PlanarMenus.Architecture.Readout.PlanarArcIntervalsStatement
public import PlanarMenus.Architecture.Readout.PlanarArcVariation
public import PlanarMenus.Architecture.Readout.PlanarWinnerArcs
import PlanarMenus.Foundations.Probability.TotalVariationTests
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! # Shortest-path bounds for a table of arc probabilities

The feasibility and interval calculation uses the classical difference
constraints of Dechter, Meiri and Pearl, *Temporal constraint networks*,
Artificial Intelligence 49 (1991), Theorems 3.1 and 3.3 and Corollary 3.5.
The graph results here use the existing weighted-walk library.
The cumulative coordinates use the circular-ones transformation described
in the documentation for `PlanarArc`.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset SimpleGraph PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Sequence

variable {α ι : Type*} [LinearOrder α] [Fintype ι]
  {a b : ι → α} {lo hi : ι → ℝ}

private theorem le_sectorIntervalCost_iff (u v : α) (x : ℝ) :
    x ≤ sectorIntervalCost a b lo hi u v ↔
      x ≤ sectorWrap v u ∧
      (∀ i, a i = u → b i = v → x ≤ hi i - sectorWrap u v) ∧
      (∀ i, b i = u → a i = v → x ≤ sectorWrap v u - lo i) := by
  unfold sectorIntervalCost
  rw [le_inf'_iff]
  constructor
  · intro h
    refine ⟨h none (mem_univ _), fun i ha hb => ?_, fun i hb ha => ?_⟩
    · simpa only [ha, hb, and_self, ite_true] using h (some (.inl i)) (mem_univ _)
    · simpa only [ha, hb, and_self, ite_true] using h (some (.inr i)) (mem_univ _)
  · rintro ⟨h, hf, hr⟩ (_ | (i | i)) _
    · exact h
    · by_cases he : a i = u ∧ b i = v
      · simpa only [ite_eq_left he] using hf i he.1 he.2
      · simpa only [ite_eq_right he] using h
    · by_cases he : b i = u ∧ a i = v
      · simpa only [ite_eq_left he] using hr i he.1 he.2
      · simpa only [ite_eq_right he] using h

/-- The constraints from a complete directed graph give precisely
nonnegative arc masses and the supplied interval restrictions. -/
theorem sectorIntervalPotential_iff (X : α → ℝ) :
    IsEdgePotential ⊤ (sectorIntervalCost a b lo hi) X ∧
        (∀ i, a i = b i → 0 ∈ Set.Icc (lo i) (hi i)) ↔
      (∀ u v, 0 ≤ X v - X u + sectorWrap u v) ∧
        (∀ i, X (b i) - X (a i) + sectorWrap (a i) (b i) ∈ Set.Icc (lo i) (hi i)) := by
  constructor
  · rintro ⟨h, hz⟩
    constructor
    · intro u v
      by_cases he : v = u
      · simp [he, sectorWrap]
      have hle := ((le_sectorIntervalCost_iff _ _ _).mp (h ((top_adj v u).mpr he))).1
      linarith
    · intro i
      by_cases he : a i = b i
      · simpa [he, sectorWrap] using hz i he
      have hu := ((le_sectorIntervalCost_iff _ _ _).mp
        (h ((top_adj _ _).mpr he))).2.1 i rfl rfl
      have hl := ((le_sectorIntervalCost_iff _ _ _).mp
        (h ((top_adj _ _).mpr (Ne.symm he)))).2.2 i rfl rfl
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hn, hr⟩
    refine ⟨?_, fun i he => by simpa [he, sectorWrap] using hr i⟩
    intro u v _
    refine (le_sectorIntervalCost_iff u v _).mpr ⟨by linarith [hn v u], ?_, ?_⟩
    · rintro i rfl rfl
      linarith [(hr i).2]
    · rintro i rfl rfl
      linarith [(hr i).1]

variable [Fintype α] [Nonempty α]

/-- An admissible potential gives a normalized sector law. Its cumulative
sums agree with the given potential up to an additive constant. -/
theorem sectorIntervalLaw_of_potential {X : α → ℝ}
    (h : IsEdgePotential ⊤ (sectorIntervalCost a b lo hi) X)
    (hz : ∀ i, a i = b i → 0 ∈ Set.Icc (lo i) (hi i)) :
    ∃ p, FitsArcIntervals a b lo hi p ∧
      ∀ u v, eventMass p (sectorArc u v) = X v - X u + sectorWrap u v := by
  obtain ⟨hn, hr⟩ := (sectorIntervalPotential_iff X).mp ⟨h, hz⟩
  let z : α := univ.min' univ_nonempty
  obtain ⟨p, hp⟩ := LinearMap.surjective_of_injective sectorTails_injective
    (fun x => X z - X x + 1)
  have hone : (∑ x, p x) = 1 := by
    rw [← sectorTails_min, hp]
    change X z - X z + 1 = 1
    ring
  have he (u v : α) : eventMass p (sectorArc u v) = X v - X u + sectorWrap u v := by
    rw [sectorArc_mass, hone, hp, sectorWrap]
    ring
  refine ⟨p, ⟨⟨fun x => ?_, hone⟩, fun i => by rw [he]; exact hr i⟩, he⟩
  rcases subsingleton_or_nontrivial α with hα | hα
  · have hx : (∑ y, p y) = p x :=
      sum_eq_single_of_mem x (mem_univ _) fun y _ hne => (hne (hα.elim _ _)).elim
    rw [← hx, hone]
    exact zero_le_one
  · have hn' := hn x (sectorNext x)
    rwa [← he, sectorArc_next, eventMass_singleton] at hn'

omit [Nonempty α] in
theorem FitsArcIntervals.potential {p : α → ℝ} (h : FitsArcIntervals a b lo hi p) :
    IsEdgePotential ⊤ (sectorIntervalCost a b lo hi) (fun x => -sectorTails p x) ∧
      (∀ i, a i = b i → 0 ∈ Set.Icc (lo i) (hi i)) := by
  apply (sectorIntervalPotential_iff _).mpr
  have he (u v : α) : -sectorTails p v - -sectorTails p u + sectorWrap u v =
      eventMass p (sectorArc u v) := by
    rw [sectorArc_mass, h.1.sum_eq_one, sectorWrap]
    ring
  exact ⟨fun u v => by rw [he]; exact eventMass_nonneg h.1.nonneg _,
    fun i => by rw [he]; exact h.2 i⟩

theorem sectorIntervalCriterion (a b : ι → α) (lo hi : ι → ℝ) :
    SectorIntervalCriterion a b lo hi := by
  let cost := sectorIntervalCost a b lo hi
  have hf : (∃ p, FitsArcIntervals a b lo hi p) ↔ ArcIntervalsConsistent a b lo hi := by
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨he, hz⟩ := hp.potential
      exact ⟨hz, fun u q _ => he.nonnegativeClosedWalks u q⟩
    · rintro ⟨hz, hwalk⟩
      obtain ⟨X, hX⟩ := exists_edgePotential_iff.mpr
        ((nonnegativeClosedWalks_iff_short cost).mpr hwalk)
      obtain ⟨p, hp, _⟩ := sectorIntervalLaw_of_potential hX hz
      exact ⟨p, hp⟩
  refine ⟨hf, fun hc u v t => ?_⟩
  obtain ⟨q, hq⟩ := hf.mpr hc
  have diff := edgePotential_sub_iff hq.potential.1 u v (t - sectorWrap u v)
  constructor
  · rintro ⟨p, hp, rfl⟩
    have bound := diff.mp ⟨_, hp.potential.1, by
      rw [sectorArc_mass, hp.1.sum_eq_one, sectorWrap]
      ring⟩ reachable_top
    exact ⟨by linarith [bound.1], by linarith [bound.2]⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨X, hX, ht⟩ := diff.mpr fun _ => ⟨by linarith, by linarith⟩
    obtain ⟨p, hp, he⟩ := sectorIntervalLaw_of_potential hX hc.1
    exact ⟨p, hp, by rw [he, ht, sub_add_cancel]⟩

theorem planarIntervalCriterion {I : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ × ℝ)
    (root : RankingPair I) (S : ι → Set I) (i : ι → I) (lo hi : ι → ℝ)
    (hS : ∀ k, (S k).Nontrivial) : PlanarIntervalCriterion F root S i lo hi := by
  classical
  choose a b hab using fun k => planarSectorWins_arc F root (hS k) (i k)
  have : Nonempty (PlanarSector F root) := ⟨planarRay F root root⟩
  refine ⟨a, b, hab, ?_⟩
  simp only [hab]
  exact sectorIntervalCriterion a b lo hi

end PlanarMenus.Architecture.Readout
