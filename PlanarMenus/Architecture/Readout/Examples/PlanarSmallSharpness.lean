module

public import PlanarMenus.Architecture.Readout.Examples.PlanarSmallSharpnessStatement
public import PlanarMenus.Architecture.Readout.PlanarSmallPolygon
public import PlanarMenus.Architecture.Readout.PlanarParabola
import Mathlib.Tactic

/-! # Sharpness of both pair-and-triple distances

The two backward sides spanning three steps in the cyclic ordering
are leaves. Their neighbours are disjoint directed segments and cannot
be consecutive sides of any single menu.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout.Examples

private def ray34 : RankingPair (Fin 4) := ⟨(3, 2), by decide⟩
private def ray21 : RankingPair (Fin 4) := ⟨(0, 1), by decide⟩
private def ray43 : RankingPair (Fin 4) := ⟨(2, 3), by decide⟩

/-- The other comparisons either point back from the reference ray or
fall into the second comparison's winning half-circle. -/
private theorem four_signs (e : RankingPair (Fin 4)) :
    e = ray34 ∨ e = ray21 ∨ e = ray43 ∨
    0 < planarSlope (dyadicParabola 4) ray34 ⟨(e.val.2, e.val.1), e.property.symm⟩ ∨
    0 < planarSlope (dyadicParabola 4) ray21 e := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  change i ≠ j at hij
  fin_cases i <;> fin_cases j <;>
    first | contradiction | norm_num [ray34, ray21, ray43, Subtype.ext_iff, planarSlope,
      rankingDelta, dyadicParabola]

private theorem four_singleton :
    let r := planarRay (dyadicParabola 4) ray34
    sectorArc (r ray34) (r ray21) = {r ray34} := by
  let r := planarRay (dyadicParabola 4) ray34
  have hf := dyadicParabola_injective 4
  have hp := dyadicParabola_noParallel 4
  have hne : r ray34 ≠ r ray21 := (planarRay_injective ray34 hf hp).ne (by decide)
  have hmem : r ray21 ∈ rayHalf (r ray34) :=
    planarRay_mem_of_pos ray34 hf (e := ray34) (f := ray21) (by
      norm_num [ray34, ray21, planarSlope, rankingDelta, dyadicParabola])
  have hself (x : PlanarSector (dyadicParabola 4) ray34) : x ∈ rayHalf x := by
    obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective x
    simp [mem_rayHalf]
  change sectorArc (r ray34) (r ray21) = {r ray34}
  ext x
  constructor
  · intro hx
    rw [← rayHalf_inter_opposite hmem, rayHalf_oppositeRay] at hx
    obtain ⟨e, he⟩ := planarRay_surjective _ ray34 hf x
    subst x
    rcases four_signs e with h | h | h | h | h
    · subst e
      rfl
    · subst e
      exact (hx.2 (hself _)).elim
    · subst e
      have hrev : r ray43 = oppositeRay (r ray34) :=
        planarRay_reverse _ ray34 hf ray34
      change r ray43 ∈ rayHalf (r ray34) ∩ (rayHalf (r ray21))ᶜ at hx
      rw [hrev] at hx
      exact ((opposite_mem_rayHalf _ _).mp hx.1 (hself _)).elim
    · have ht := planarRay_mem_of_pos ray34 hf h
      rw [planarRay_reverse _ ray34 hf e] at ht
      exact ((opposite_mem_rayHalf _ _).mp ht hx.1).elim
    · exact (hx.2 (planarRay_mem_of_pos ray34 hf h)).elim
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    unfold sectorArc
    split
    · exact ⟨le_rfl, lt_of_le_of_ne (by assumption) hne⟩
    · exact Or.inl (Set.mem_Ici.mpr le_rfl)

theorem planarSmallSharpness : PlanarSmallSharpness := by
  obtain ⟨hf, hp, hc⟩ := dyadicParabolaGeneric 4
  let r := planarRay (dyadicParabola 4) ray34
  have hne : r ray34 ≠ r ray21 := (planarRay_injective ray34 hf hp).ne (by decide)
  have : Nontrivial (PlanarSector (dyadicParabola 4) ray34) := nontrivial_of_ne _ _ hne
  have hnext : sectorNext (r ray34) = r ray21 :=
    (sectorArc_endpoints_eq hne (four_singleton.trans (sectorArc_next _).symm)).2.symm
  have hd := planarSmall_disjoint_sides ray34 hf hp hc (by decide) (i := 2) (j := 0)
    (by decide) (by decide) (by decide)
  refine ⟨hnext, hd.1, ?_⟩
  rw [SimpleGraph.dist_comm]
  exact hd.2

end PlanarMenus.Architecture.Readout.Examples
