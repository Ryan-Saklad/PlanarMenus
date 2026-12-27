module

public import PlanarMenus.Architecture.Readout.PlanarSectorLawStatement
public import PlanarMenus.Architecture.Readout.PlanarSectorRealization
import PlanarMenus.Foundations.Probability.Bridges
import Mathlib.Tactic

/-! # Exact transfer between measurable states and finite ranking sectors

The measurable comparison cells are disjoint and exhaustive almost
surely. In the other direction, pushing a finite probability vector to
one representative per cell realizes that vector by a measure on weights.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open MeasureTheory PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Choice

noncomputable section

variable {I Ω ι : Type*} [MeasurableSpace Ω]
  (F : I → ℝ × ℝ) (root : RankingPair I) (w : Ω → ℝ × ℝ)
  [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem measurable_planar_cell (hw : Measurable w) (x : PlanarSector F root) :
    MeasurableSet {ω | PlanarRepresents F root x (w ω)} := by
  classical
  have hscore (i : I) : Measurable (fun ω => planarScore F (w ω) i) :=
    (measurable_const.mul (measurable_fst.comp hw)).add
      (measurable_const.mul (measurable_snd.comp hw))
  let E (e : RankingPair I) := if x ∈ rayHalf (planarRay F root e)
    then planarBeats F w e else (planarBeats F w e)ᶜ
  have he : {ω | PlanarRepresents F root x (w ω)} = ⋂ e, E e := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, PlanarRepresents]
    refine forall_congr' fun e => ?_
    by_cases h : x ∈ rayHalf (planarRay F root e) <;> simp [E, h, planarBeats]
  rw [he]
  refine MeasurableSet.iInter fun e => ?_
  have hm : MeasurableSet (planarBeats F w e) := measurableSet_lt (hscore _) (hscore _)
  unfold E
  split <;> first | exact hm | exact hm.compl

omit [Fintype I] [DecidableEq I] in
private theorem planarRepresents_unique (hf : Function.Injective F)
    {x y : PlanarSector F root} {u : ℝ × ℝ}
    (hx : PlanarRepresents F root x u) (hy : PlanarRepresents F root y u) : x = y := by
  apply rayHalf_separates
  intro r
  obtain ⟨e, rfl⟩ := planarRay_surjective F root hf r
  exact (hx e).symm.trans (hy e)

/-- The mass of any event constant on strict comparison cells. -/
theorem planarSectorLaw_event (hf : Function.Injective F) (hw : Measurable w)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hp : ∀ᵐ ω ∂P, Function.Injective (planarScore F (w ω)))
    (A : Set Ω) (B : Set (PlanarSector F root))
    (hb : ∀ ω x, PlanarRepresents F root x (w ω) → (ω ∈ A ↔ x ∈ B)) :
    P.real A = eventMass (planarSectorLaw F root w P) B := by
  classical
  let T := Finset.univ.filter fun x => x ∈ B
  let E (x : PlanarSector F root) := {ω | PlanarRepresents F root x (w ω)}
  have hd : (↑T : Set (PlanarSector F root)).PairwiseDisjoint E := by
    intro x _ y _ hne
    exact Set.disjoint_left.mpr fun _ hx hy => hne (planarRepresents_unique F root hf hx hy)
  have he : A =ᵐ[P] ⋃ x ∈ T, E x := by
    filter_upwards [hp] with ω hω
    simp only [Set.mem_iUnion, T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := planarSector_of_strict F root hf (w ω) hω
      exact ⟨x, (hb ω x hx).mp h, hx⟩
    · rintro ⟨x, hx, he⟩
      exact (hb ω x he).mpr hx
  rw [measureReal_congr he, measureReal_biUnion_finset hd
    (fun x _ => measurable_planar_cell F root w hw x), eventMass_eq_sum_filter]
  rfl

theorem planarSectorLawBridge (hf : Function.Injective F) (hw : Measurable w) :
    PlanarSectorLawBridge F root w := by
  intro P _ hp
  have hm := planarSectorLaw_event F root w hf hw P hp
  constructor
  · refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
    simpa using (hm Set.univ Set.univ fun _ _ _ => Iff.rfl).symm
  · exact fun S i => hm _ _ fun _ _ hx => (hx.wins_iff S i).symm

/-- Sector-law equality is exactly equality of the full ranking laws. -/
theorem samePlanarRankings_iff (hf : Function.Injective F) (hw : Measurable w)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : ∀ᵐ ω ∂P, Function.Injective (planarScore F (w ω)))
    (hq : ∀ᵐ ω ∂Q, Function.Injective (planarScore F (w ω))) :
    SamePlanarRankings F w P Q ↔ planarSectorLaw F root w P = planarSectorLaw F root w Q := by
  classical
  constructor
  · intro h
    funext x
    let b (e : RankingPair I) := decide (x ∈ rayHalf (planarRay F root e))
    simpa only [b, decide_eq_true_eq, planarSectorLaw, PlanarRepresents, planarBeats,
      Set.mem_ofPred_eq, id_eq]
      using h b
  · intro h b
    let A := {ω | ∀ e, ω ∈ planarBeats F w e ↔ b e = true}
    let B := {x | ∀ e, x ∈ rayHalf (planarRay F root e) ↔ b e = true}
    have he (ω : Ω) (x : PlanarSector F root) (hx : PlanarRepresents F root x (w ω)) :
        ω ∈ A ↔ x ∈ B := forall_congr' fun e => iff_congr (hx e) Iff.rfl
    exact (planarSectorLaw_event F root w hf hw P hp A B he).trans
      ((congrArg (fun p => eventMass p B) h).trans
        (planarSectorLaw_event F root w hf hw Q hq A B he).symm)

theorem realizesPlanarLaws (hf : Function.Injective F) : RealizesPlanarLaws F root := by
  intro p hp
  let : MeasurableSpace (PlanarSector F root) := ⊤
  have : MeasurableSingletonClass (PlanarSector F root) := ⟨fun _ => trivial⟩
  choose u hu hu' using planarSector_realized F root hf
  have hm : Measurable u := measurable_of_finite _
  let μ := toMeasure p hp
  refine ⟨μ.map u, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    (show IsProbabilityMeasure μ by unfold μ; infer_instance), ?_, ?_⟩
  · filter_upwards [ae_map_mem_range (μ := μ) (Set.finite_range u).measurableSet
      hm.aemeasurable] with v hv
    obtain ⟨x, rfl⟩ := hv
    exact hu x
  · funext x
    have he : u ⁻¹' {v | PlanarRepresents F root x (id v)} = {x} := by
      ext y
      exact ⟨fun hy => planarRepresents_unique F root hf (hu' y) hy, fun hy => by
        obtain rfl : y = x := hy
        exact hu' y⟩
    unfold planarSectorLaw
    rw [map_measureReal_apply hm (measurable_planar_cell F root id measurable_id x), he]
    exact toMeasure_real_singleton hp x

/-- The same endpoint criterion applies directly to arbitrary probability
laws on real planar weights with almost surely strict scores. -/
theorem planarMeasureGraph (hf : Function.Injective F) (S : ι → Set I)
    (i : ι → I) (hs : ∀ k, (S k).Nontrivial) : PlanarMeasureGraph F root S i := by
  obtain ⟨a, b, hab, he⟩ := planarReportCriterion F root S i hs
  refine ⟨a, b, hab, Iff.trans ?_ he⟩
  have bridge := planarSectorLawBridge F root id hf measurable_id
  constructor
  · intro h p q hp hq hmeas
    obtain ⟨P, hP, hp', rfl⟩ := realizesPlanarLaws F root hf p hp
    obtain ⟨Q, hQ, hq', rfl⟩ := realizesPlanarLaws F root hf q hq
    apply (samePlanarRankings_iff F root id hf measurable_id P Q hp' hq').mp
    apply h P Q hp' hq'
    exact fun k => ((bridge P hp').2 (S k) (i k)).trans
      ((hmeas k).trans ((bridge Q hq').2 (S k) (i k)).symm)
  · intro h P Q _ _ hp hq hmeas
    apply (samePlanarRankings_iff F root id hf measurable_id P Q hp hq).mpr
    apply h _ _ (bridge P hp).1 (bridge Q hq).1
    exact fun k => ((bridge P hp).2 (S k) (i k)).symm.trans
      ((hmeas k).trans ((bridge Q hq).2 (S k) (i k)))

end

end PlanarMenus.Architecture.Readout
