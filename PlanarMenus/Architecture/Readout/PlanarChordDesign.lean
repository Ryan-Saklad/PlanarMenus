module

public import PlanarMenus.Architecture.Readout.PlanarChordDesignStatement
public import PlanarMenus.Architecture.Readout.PlanarPerturbation
public import PlanarMenus.Architecture.Readout.PlanarOrientation
import Mathlib.Tactic

/-! # Extending a menu design by one surrounded label

Adding a positive triangle at each radial turn attaches the new directed
chords to the old ones. The argument takes place on the labels. Only the
final identification step interprets potentials on actual ranking sectors.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset PlanarMenus.Foundations.Probability

variable {I : Type*} {F : I → ℝ × ℝ} {S : Finset I} {D : Finset (Finset I)}
  {U : I → I → ℝ} {a b c x : I}

theorem LeftMenuEdge.triangle [DecidableEq I] (h : 0 < planarTurn F a b c) :
    LeftMenuEdge F {a,b,c} a b := by
  refine ⟨by simp, by simp, (planarTurn_ne h).1, ?_⟩
  intro k hk hka hkb
  have he : k = c := by simpa [hka, hkb] using hk
  exact he.symm ▸ h

theorem IsMenuPotential.triangle [DecidableEq I] (hu : IsMenuPotential F D U)
    (hm : ({a,b,c} : Finset I) ∈ D) (h : 0 < planarTurn F a b c) :
    U a b = U b c ∧ U b c = U c a := by
  have h₁ : ({b,c,a} : Finset I) = {a,b,c} := by ext; simp; tauto
  have h₂ : ({c,a,b} : Finset I) = {a,b,c} := by ext; simp; tauto
  have hab := LeftMenuEdge.triangle h
  rw [planarTurn_cycle] at h
  have hbc := LeftMenuEdge.triangle h
  rw [h₁] at hbc
  rw [planarTurn_cycle] at h
  have hca := LeftMenuEdge.triangle h
  rw [h₂] at hca
  exact ⟨hu _ hm _ _ _ hab hbc, hu _ hm _ _ _ hbc hca⟩

private theorem budget_step {m : ℕ} (hm : 2 ≤ m) :
    minimumWholeMenuCost m + m ≤ minimumWholeMenuCost (m + 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm
  · decide
  by_cases he : m = 3
  · subst m
    decide
  have h : 4 ≤ m := by omega
  have he : (m + 1) * (m + 1) = m * m + 2*m + 1 := by ring
  unfold minimumWholeMenuCost
  rw [he]
  split_ifs <;> omega

private theorem ConnectsChords.extend [DecidableEq I] (hd : ConnectsChords F S D)
    (T : Finset (I × I)) (ht : ∀ e ∈ T, e.1 ∈ S ∧ e.2 ∈ S ∧ 0 < planarTurn F x e.1 e.2)
    (outgoing : ∀ i ∈ S, ∃ j, (i,j) ∈ T) (incoming : ∀ i ∈ S, ∃ j, (j,i) ∈ T) :
    ConnectsChords F (insert x S) (D ∪ T.image (fun e => {x,e.1,e.2})) := by
  intro U hu
  obtain ⟨z, hz⟩ := hd U (fun M h => hu M (mem_union_left _ h))
  have link {i j : I} (h : (i,j) ∈ T) : U x i = z ∧ U j x = z := by
    obtain ⟨hi, hj, hturn⟩ := ht (i,j) h
    have hij := hz i hi j hj (planarTurn_ne hturn).2.1
    have he := hu.triangle (mem_union_right _ (mem_image_of_mem _ h)) hturn
    exact ⟨he.1.trans hij, he.2.symm.trans hij⟩
  refine ⟨z, ?_⟩
  intro i hi₀ j hj₀ hij
  rcases mem_insert.mp hi₀ with rfl | hi
  · have hj' := (mem_insert.mp hj₀).resolve_left hij.symm
    obtain ⟨k, hk⟩ := outgoing j hj'
    exact (link hk).1
  · rcases mem_insert.mp hj₀ with rfl | hj
    · obtain ⟨k, hk⟩ := incoming i hi
      exact (link hk).2
    · exact hz i hi j hj hij

/-- One menu per previous label suffices for an insertion around which
the radial cover uses positive turns. -/
theorem PlanarChordDesign.insert [DecidableEq I] (hd : PlanarChordDesign F S)
    (hs : 2 ≤ S.card) (hx : x ∉ S) (hr : RadialMenuCover F x S) :
    PlanarChordDesign F (insert x S) := by
  obtain ⟨D, hD, hsize, hd⟩ := hd
  obtain ⟨T, hT, ht, ho, hi⟩ := hr
  let add := T.image (fun e => ({x,e.1,e.2} : Finset I))
  refine ⟨D ∪ add, ?_, ?_, hd.extend T ht ho hi⟩
  · rw [card_insert_of_notMem hx]
    exact (card_union_le D add).trans
      ((Nat.add_le_add hD (card_image_le.trans hT)).trans (budget_step hs))
  · intro M hm
    rcases mem_union.mp hm with hm | hm
    · exact ⟨(hsize _ hm).1.trans (subset_insert _ _), (hsize _ hm).2⟩
    · obtain ⟨⟨i,j⟩, he, rfl⟩ := mem_image.mp hm
      obtain ⟨h₁,h₂,h₃⟩ := ht (i,j) he
      obtain ⟨hxi,hij,hjx⟩ := planarTurn_ne h₃
      refine ⟨insert_subset_iff.mpr ⟨mem_insert_self _ _, insert_subset_iff.mpr
        ⟨mem_insert_of_mem h₁, singleton_subset_iff.mpr (mem_insert_of_mem h₂)⟩⟩, ?_⟩
      exact .inr (by simp [hxi, hij, hjx.symm])

/-- A connecting design forces equality of every sector mass. For this
implication, parallel chords are harmless since the potential comes from
the actual endpoints of the observed arcs. -/
theorem ConnectsChords.identifies {n : ℕ} {F : Fin n → ℝ × ℝ}
    (root : RankingPair (Fin n)) (hf : Function.Injective F) {D : Finset (Finset (Fin n))}
    (hd : ConnectsChords F univ D) : IdentifyingPlanarMenus F root D := by
  intro p q hp hq he
  let V := sectorTails (p - q)
  let U (i j : Fin n) := if h : j ≠ i then V (planarRay F root ⟨(j,i),h⟩) else 0
  have hu : IsMenuPotential F D U := by
    intro M hM i j k hij hjk
    obtain ⟨hi, hj, hij, left⟩ := hij
    obtain ⟨_, hk, hjk, right⟩ := hjk
    have h := congrFun (congrFun he ⟨M, hM⟩) j
    change eventMass p (planarSectorWins F root M j) =
      eventMass q (planarSectorWins F root M j) at h
    rw [planar_polygon_arc root hf hj hi hk hij.symm hjk.symm left right] at h
    have hc := sub_eq_zero.mp ((sectorArc_contrast hp hq _ _).symm.trans (sub_eq_zero.mpr h))
    simpa only [U, dite_eq_left hij.symm, dite_eq_left hjk.symm] using hc
  obtain ⟨z, hz⟩ := hd U hu
  have hconst (r : PlanarSector F root) : sectorTails (p-q) r = z := by
    obtain ⟨⟨⟨i,j⟩, hij⟩, rfl⟩ := planarRay_surjective F root hf r
    change i ≠ j at hij
    simpa only [U, dite_eq_left hij] using hz j (mem_univ _) i (mem_univ _) hij.symm
  have : Nonempty (PlanarSector F root) := ⟨planarRay F root root⟩
  have hz0 := hconst (univ.min' univ_nonempty)
  rw [sectorTails_min, Pi.sub_def, sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self] at hz0
  apply sectorTails_injective
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact funext fun r => (hconst r).trans hz0.symm

end PlanarMenus.Architecture.Readout
