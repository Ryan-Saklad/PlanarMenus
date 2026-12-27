module

public import PlanarMenus.Architecture.Readout.PlanarUniversalStatement
public import PlanarMenus.Architecture.Readout.PlanarChordDesign
public import PlanarMenus.Architecture.Readout.PlanarParabola
import Mathlib.Tactic

/-! # Which oriented chords can a universal design omit?

When each chord has its own comparison line, every potential on oriented
chords is a potential on the sector boundaries. For binary and ternary
menus every observed endpoint pair is given by consecutive polygon sides.
Thus chord connectivity is necessary on generic configurations.
A pair placed on the hull contributes an inward normal
that no larger menu can observe.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset SimpleGraph PlanarMenus.Foundations.Probability
open scoped Fin.CommRing

variable {I : Type*} [DecidableEq I] {F : I → ℝ × ℝ} {M : Finset I} {i j k : I}

theorem LeftMenuEdge.pair (F : I → ℝ × ℝ) (hij : i ≠ j) :
    LeftMenuEdge F {i, j} i j := by
  refine ⟨by simp, by simp, hij, ?_⟩
  intro x hx hxi hxj
  simp [hxi, hxj] at hx

private theorem triangle_incident (hM : M = {i, j, k}) (ht : 0 < planarTurn F j i k) :
    LeftMenuEdge F M j i ∧ LeftMenuEdge F M i k := by
  have hm : M = {j, i, k} := by rw [hM]; ext; simp; tauto
  have hn : M = {i, k, j} := by rw [hM]; ext; simp; tauto
  exact ⟨hm.symm ▸ LeftMenuEdge.triangle ht,
    hn.symm ▸ LeftMenuEdge.triangle (by rw [← planarTurn_cycle]; exact ht)⟩

private theorem small_menu_incident (hp : NoParallelChords F)
    (hM : M.card = 2 ∨ M.card = 3) (hi : i ∈ M) :
    ∃ j k, LeftMenuEdge F M j i ∧ LeftMenuEdge F M i k := by
  have hrec := insert_erase hi
  have hx : i ∉ M.erase i := notMem_erase _ _
  have hcard := card_erase_of_mem hi
  rcases hM with hm | hm
  · obtain ⟨j, hj⟩ := card_eq_one.mp (by omega : (M.erase i).card = 1)
    have hij : i ≠ j := by simpa [hj] using hx
    rw [hj] at hrec
    refine ⟨j, j, ?_, ?_⟩
    · rw [← hrec, pair_comm]
      exact LeftMenuEdge.pair F hij.symm
    · rw [← hrec]
      exact LeftMenuEdge.pair F hij
  · obtain ⟨j, k, hjk, he⟩ := card_eq_two.mp (by omega : (M.erase i).card = 2)
    have hne : i ≠ j ∧ i ≠ k := by simpa [he] using hx
    rw [he] at hrec
    rcases hp.turn_or hne.1.symm hne.2 hjk.symm with ht | ht
    · exact ⟨j, k, triangle_incident hrec.symm ht⟩
    rw [planarTurn_cycle] at ht
    have hm' : M = {i, k, j} := by rw [← hrec]; ext; simp; tauto
    exact ⟨k, j, triangle_incident hm' ht⟩

section Necessity

variable {n : ℕ} {F : Fin n → ℝ × ℝ} {root : RankingPair (Fin n)}
  {D : Finset (Finset (Fin n))}

/-- For generic configurations, identification by pairs and triples
is equivalent to constancy of all preserved directed-chord potentials. -/
theorem IdentifyingPlanarMenus.connects (hd : IdentifyingPlanarMenus F root D)
    (hf : Function.Injective F) (hp : NoParallelChords F)
    (hs : ∀ M ∈ D, M.card = 2 ∨ M.card = 3) : ConnectsChords F univ D := by
  intro U hU
  let L := Equiv.ofBijective (planarRay F root)
    ⟨planarRay_injective root hf hp, planarRay_surjective F root hf⟩
  let V (x) := U (L.symm x).val.2 (L.symm x).val.1
  have eval (i j : Fin n) (hij : i ≠ j) :
      V (planarRay F root ⟨(i, j), hij⟩) = U j i := by
    change V (L ⟨(i, j), hij⟩) = _
    simp only [V, Equiv.symm_apply_apply]
  have arcs (z : D × Fin n) : ∃ x y, planarSectorWins F root z.1.val z.2 =
      sectorArc x y ∧ V x = V y := by
    by_cases hi : z.2 ∈ z.1.val
    · obtain ⟨j, k, hj, hk⟩ := small_menu_incident hp (hs _ z.1.property) hi
      have he := planar_polygon_arc root hf (M := (z.1.val : Set (Fin n))) hi hj.1 hk.2.1 hj.2.2.1.symm hk.2.2.1.symm
        hj.2.2.2 hk.2.2.2
      refine ⟨_, _, he, ?_⟩
      rw [eval, eval]
      exact hU _ z.1.property _ _ _ hj hk
    · refine ⟨planarRay F root root, planarRay F root root, ?_, rfl⟩
      ext x
      simp [planarSectorWins, hi, sectorArc]
  choose a b he hV using arcs
  have ha : ArcsIdentify a b := by
    intro p q h₁ h₂ ht
    apply hd p q h₁ h₂
    funext M i
    change eventMass p (planarSectorWins F root M.val i) =
      eventMass q (planarSectorWins F root M.val i)
    simpa only [← he (M, i)] using ht (M, i)
  have : Nonempty (PlanarSector F root) := ⟨planarRay F root root⟩
  have hc := (arcsIdentify_iff_connected a b).mp ha
  have const (x y) : V x = V y := by
    obtain ⟨p⟩ := hc x y
    induction p with
    | nil => rfl
    | cons e _ ih =>
      apply Eq.trans _ ih
      rcases e.2 with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
      · exact hV z
      · exact (hV z).symm
  refine ⟨V (planarRay F root root), fun i _ j _ hij => ?_⟩
  rw [← eval _ _ hij.symm]
  exact const _ _

/-- A backward hull side can only be exposed by asking its pair. -/
theorem ConnectsChords.requires_side (hd : ConnectsChords F univ D) {i j : Fin n}
    (hij : i ≠ j) (hr : ∀ k, k ≠ i → k ≠ j → 0 < planarTurn F j i k) :
    ({i, j} : Finset (Fin n)) ∈ D := by
  by_contra hmiss
  let U (u v : Fin n) : ℝ := if u = i ∧ v = j then 1 else 0
  have vanishes {M : Finset (Fin n)} (hm : M ∈ D) {x y} (he : LeftMenuEdge F M x y) :
      U x y = 0 := by
    apply ite_eq_right
    rintro ⟨hx, hy⟩
    subst x
    subst y
    apply hmiss
    suffices M = {i, j} by exact this ▸ hm
    have hs : ({i, j} : Finset (Fin n)) ⊆ M :=
      insert_subset_iff.mpr ⟨he.1, singleton_subset_iff.mpr he.2.1⟩
    refine Subset.antisymm ?_ hs
    intro k hk
    by_contra h
    have hn : k ≠ i ∧ k ≠ j := by simpa using h
    have hl := he.2.2.2 k hk hn.1 hn.2
    have ht := hr k hn.1 hn.2
    rw [planarTurn_cycle, planarTurn_swap] at ht
    linarith
  have hU : IsMenuPotential F D U := fun M hm _ _ _ h g =>
    (vanishes hm h).trans (vanishes hm g).symm
  obtain ⟨z, hz⟩ := hd U hU
  have he := (hz i (mem_univ _) j (mem_univ _) hij).trans
    (hz j (mem_univ _) i (mem_univ _) hij.symm).symm
  simp [U, hij] at he

private theorem side_configuration {i j : Fin n} (hij : i ≠ j) :
    ∃ G : Fin n → ℝ × ℝ, Function.Injective G ∧ NoParallelChords G ∧
      ∀ k, k ≠ i → k ≠ j → 0 < planarTurn G j i k := by
  let g (x : Fin n) : Fin (n + 2) :=
    if x = j then 0 else if x = i then ⟨1, by omega⟩ else ⟨x.val + 2, by omega⟩
  have gval (x) : (g x).val = if x = j then 0 else if x = i then 1 else x.val + 2 := by
    unfold g
    split_ifs <;> rfl
  have hg : Function.Injective g := by
    intro x y he
    have hval := congrArg Fin.val he
    rw [gval, gval] at hval
    split_ifs at hval <;> omega
  let E (e : RankingPair (Fin n)) : RankingPair (Fin (n + 2)) :=
    ⟨(g e.1.1, g e.1.2), hg.ne e.2⟩
  obtain ⟨hf, hp, hc⟩ := dyadicParabolaGeneric (n + 2)
  refine ⟨dyadicParabola (n + 2) ∘ g, hf.comp hg, ?_, ?_⟩
  · intro e f h
    rcases hp (E e) (E f) h with he | he
    · left
      apply Subtype.ext
      have hval := congrArg Subtype.val he
      exact Prod.ext (hg (congrArg Prod.fst hval)) (hg (congrArg Prod.snd hval))
    · right
      exact Prod.ext (hg (congrArg Prod.fst he)) (hg (congrArg Prod.snd he))
  · intro k hki hkj
    apply hc (g j) (g i) (g k)
    · simp [g, hij]
    · simp [g, hij, hki, hkj]

/-- Every pair of labels can be a hull side in some generic configuration.
The corresponding binary question is therefore mandatory. -/
theorem UniversalPlanarMenus.all_pairs (hd : UniversalPlanarMenus D)
    (hs : ∀ M ∈ D, M.card = 2 ∨ M.card = 3) : AllPairMenus D := by
  intro i j hij
  obtain ⟨G, hf, hp, hside⟩ := side_configuration hij
  have hc := (hd G ⟨(i,j), hij⟩ hf).connects hf hp hs
  exact hc.requires_side hij hside

end Necessity

end PlanarMenus.Architecture.Readout
