module

public import PlanarMenus.Architecture.Readout.PlanarArcInformationStatement
public import PlanarMenus.Architecture.Readout.PlanarArcDesign
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! # Nullity and adaptive cost for ranking-sector laws

The Mathlib graph Laplacian kernel consists of componentwise constant
potentials. Cumulative sums identify this space with the measurement
kernel times one free real coordinate for the common additive constant.
For adaptive designs, the graph is formed only from queries actually made.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Sequence
open SimpleGraph Finset

noncomputable section

variable {ι α O : Type*} [Fintype α] [LinearOrder α]

omit [LinearOrder α] in
theorem mem_sectorMeasurements_ker {events : ι → Set α} {d : α → ℝ} :
    d ∈ (sectorMeasurements events).ker ↔
      (∑ x, d x) = 0 ∧ ∀ i, eventMass d (events i) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨congrFun h none, fun i => congrFun h (some i)⟩
  · rintro ⟨ht, he⟩
    ext i
    cases i with
    | none => exact ht
    | some i => exact he i

/-- The total-mass constraint removes exactly one potential constant. -/
theorem sectorNullity [Nonempty α] (a b : ι → α) : SectorNullity a b := by
  classical
  let events := fun i => sectorArc (a i) (b i)
  let G := sectorGraph a b
  let K := (sectorMeasurements events).ker
  let F : (K × ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun w x => sectorTails w.1.val x + w.2
      map_add' := by
        intro w v
        ext x
        simp
        ring
      map_smul' := by
        intro c w
        ext x
        simp [mul_add] }
  have inj : Function.Injective F := by
    rintro ⟨d, t⟩ ⟨e, u⟩ h
    have hu := congrFun h (univ.min' univ_nonempty)
    change sectorTails d.val _ + t = sectorTails e.val _ + u at hu
    rw [sectorTails_min, sectorTails_min, (mem_sectorMeasurements_ker.mp d.property).1,
      (mem_sectorMeasurements_ker.mp e.property).1, zero_add, zero_add] at hu
    subst u
    refine Prod.ext (Subtype.ext (sectorTails_injective ?_)) rfl
    exact funext fun x => add_right_cancel (congrFun h x)
  have range_eq : F.range = (G.lapMatrix ℝ).toLin'.ker := by
    ext f
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    constructor
    · rintro ⟨⟨d, c⟩, rfl⟩
      obtain ⟨ht, he⟩ := mem_sectorMeasurements_ker.mp d.property
      have eq (i : ι) : sectorTails d.val (a i) = sectorTails d.val (b i) := by
        have hi : eventMass d.val (sectorArc (a i) (b i)) = 0 := he i
        simpa only [sectorArc_mass, ht, ite_self, add_zero, sub_eq_zero] using hi
      rw [G.lapMatrix_mulVec_eq_zero_iff_forall_adj]
      intro x y h
      change sectorTails d.val x + c = sectorTails d.val y + c
      rcases h.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> rw [eq]
    · rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
      intro hf
      obtain ⟨d, ht, h⟩ := sectorArc_of_potential f
      have hd : d ∈ K := by
        refine mem_sectorMeasurements_ker.mpr ⟨ht, fun i => ?_⟩
        change eventMass d (sectorArc (a i) (b i)) = 0
        rw [sectorArc_mass, ht, h, hf _ _ (sectorGraph_reachable a b i)]
        simp
      let z : α := univ.min' univ_nonempty
      refine ⟨(⟨d, hd⟩, f z), ?_⟩
      ext x
      change sectorTails d x + f z = f x
      have hz : sectorTails d z = 0 := (sectorTails_min d).trans ht
      have hx := h x z
      rw [hz, sub_zero] at hx
      rw [hx, sub_add_cancel]
  change Module.finrank ℝ K + 1 = Nat.card G.ConnectedComponent
  rw [Nat.card_eq_fintype_card, G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix,
    ← range_eq, LinearMap.finrank_range_of_inj inj, Module.finrank_prod, Module.finrank_self]

/-- In a deterministic adaptive strategy, group any number of scalar
reports into one query. If the output separates interior laws, the reports
from the realized queries alone must connect every sector boundary. -/
theorem connected_of_interior_transcript {Q A : Type*} (a b : ι → α)
    (group : ι → Q) (answer : (α → ℝ) → Q → A)
    (hanswer : ∀ p q i, IsProbVec p → IsProbVec q →
      (∀ j, group j = i → sectorAnswers a b p j = sectorAnswers a b q j) →
      answer p i = answer q i)
    (t : QueryTree Q A O)
    (hsep : SeparatesInterior (fun p => t.run (answer p)))
    {p : α → ℝ} (hp : IsProbVec p) (hpos : IsFullSupport p) :
    (sectorGraph (fun j : {j // group j ∈ t.queries (answer p)} => a j)
      (fun j => b j)).Connected := by
  by_contra hn
  obtain ⟨q, hq, hposq, hne, he⟩ := interior_ambiguity_of_disconnected hn hp hpos
  apply hne
  symm
  refine hsep p q hp hpos hq hposq (t.run_congr _ _ ?_)
  intro i hi
  exact hanswer p q i hp hq fun j hj => (he ⟨j, hj.symm ▸ hi⟩).symm

theorem adaptiveSectorLower (a b : ι → α) (t : QueryTree ι ℝ O) :
    AdaptiveSectorLower a b t := by
  classical
  intro hsep p hp hpos
  have hc := connected_of_interior_transcript a b id (sectorAnswers a b)
    (fun _ _ i _ _ h => h i rfl) t hsep hp hpos
  let s := t.distinctQueries (sectorAnswers a b p)
  have hc' : (sectorGraph (fun i : s => a i) (fun i => b i)).Connected := by
    apply hc.mono
    intro x y h
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩
    · exact Or.inl ⟨⟨i.val, List.mem_toFinset.mpr i.property⟩, h₁, h₂⟩
    · exact Or.inr ⟨⟨i.val, List.mem_toFinset.mpr i.property⟩, h₁, h₂⟩
  obtain ⟨u, hu, _⟩ := sectorGraph_spanning_design hc'
  have hcard : u.card ≤ s.card := (card_le_univ _).trans_eq (Fintype.card_coe _)
  rw [← hu]
  exact Nat.add_le_add_right (hcard.trans (t.card_distinctQueries_le_depth _)) _

theorem fixedSectorUpper (a b : ι → α) : FixedSectorUpper a b := by
  classical
  intro hc
  obtain ⟨s, hs, hsc⟩ := sectorGraph_spanning_design hc
  refine ⟨s.toList, by simpa using hs, fun p q hp hq he => ?_⟩
  rw [QueryTree.run_askList, QueryTree.run_askList, List.map_inj_left] at he
  exact arcsIdentify_of_connected hsc p q hp hq fun i =>
    he i (mem_toList.mpr i.property)

end

end PlanarMenus.Architecture.Readout
