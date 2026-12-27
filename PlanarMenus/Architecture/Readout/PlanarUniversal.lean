module

public import PlanarMenus.Architecture.Readout.PlanarMenuConverse
import Mathlib.Tactic

/-! # A characterization independent of the feature locations

After asking every pair, the two oriented chords on that pair have
the same potential. Each ternary menu then connects its three pairs.
Thus the usual connected coverings of pairs by triples, as studied by
Forge and Ramírez Alfonsín and by Chappelon, Knauer, Montejano and
Ramírez Alfonsín, are precisely the required triple families.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset SimpleGraph

variable {I : Type*} [DecidableEq I] {F : I → ℝ × ℝ}
  {D : Finset (Finset I)} {M : Finset I} {U : I → I → ℝ}

/-- Forget the orientation of a directed segment. -/
def menuPair (i j : I) (hij : i ≠ j) : MenuPair I :=
  ⟨{i, j}, by simp [hij]⟩

private theorem IsMenuPotential.symm (hU : IsMenuPotential F D U) (hp : AllPairMenus D)
    (i j : I) (hij : i ≠ j) : U i j = U j i := by
  exact hU _ (hp i j hij) i j i (LeftMenuEdge.pair F hij)
    (by rw [pair_comm]; exact LeftMenuEdge.pair F hij.symm)

private theorem IsMenuPotential.within_triple (hU : IsMenuPotential F D U)
    (hp : AllPairMenus D) (hn : NoParallelChords F)
    (hm : M ∈ D) (ht : M.card = 3)
    {i j k l : I} (hi : i ∈ M) (hj : j ∈ M) (hk : k ∈ M) (hl : l ∈ M)
    (hij : i ≠ j) (hkl : k ≠ l) : U i j = U k l := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht
  have hba := hU.symm hp b a hab.symm
  have hca := hU.symm hp c a hac.symm
  have hcb := hU.symm hp c b hbc.symm
  have he : U a b = U b c ∧ U b c = U c a := by
    rcases hn.turn_or hab hbc hac.symm with h | h
    · exact hU.triangle hm h
    have hm' : ({a, c, b} : Finset I) ∈ D := by
      rw [show ({a, c, b} : Finset I) = {a, b, c} by ext; simp; tauto]
      exact hm
    have ht' := hU.triangle hm' h
    grind
  simp only [mem_insert, mem_singleton] at hi hj hk hl
  grind

variable [Fintype I]

theorem menuPairGraph_reachable (hs : ∀ M ∈ D, M.card = 2 ∨ M.card = 3)
    (hm : M ∈ D) {p q : MenuPair I} (hp : p.val ⊆ M) (hq : q.val ⊆ M) :
    (menuPairGraph D).Reachable p q := by
  by_cases h : p = q
  · rw [h]
  rcases hs M hm with h₂ | h₃
  · have hp' := eq_of_subset_of_card_le hp (le_of_eq (h₂.trans p.property.symm))
    have hq' := eq_of_subset_of_card_le hq (le_of_eq (h₂.trans q.property.symm))
    exact (h (Subtype.ext (hp'.trans hq'.symm))).elim
  let z : ↥(menuTriples D) := ⟨M, mem_filter.mpr ⟨hm, h₃⟩⟩
  exact Adj.reachable (G := menuPairGraph D) ⟨h, Or.inl
    ⟨z, mem_filter.mpr ⟨mem_univ _, hp⟩, mem_filter.mpr ⟨mem_univ _, hq⟩⟩⟩

/-- A connected directed-chord experiment remains connected after
contracting the two orientations of each pair. -/
theorem ConnectsChords.pair_graph (root : RankingPair I) (hd : ConnectsChords F univ D)
    (hs : ∀ M ∈ D, M.card = 2 ∨ M.card = 3) : (menuPairGraph D).Connected := by
  classical
  have : Nonempty (MenuPair I) := ⟨menuPair _ _ root.2⟩
  refine ⟨fun p q => ?_⟩
  by_contra hmiss
  let U (i j : I) : ℝ := if h : i ≠ j then
    if (menuPairGraph D).Reachable p (menuPair i j h) then 0 else 1
    else 0
  have hu : IsMenuPotential F D U := by
    intro M hm i j k hij hjk
    have hr : (menuPairGraph D).Reachable (menuPair i j hij.2.2.1) (menuPair j k hjk.2.2.1) :=
      menuPairGraph_reachable hs hm (insert_subset_iff.mpr ⟨hij.1, singleton_subset_iff.mpr hij.2.1⟩)
        (insert_subset_iff.mpr ⟨hjk.1, singleton_subset_iff.mpr hjk.2.1⟩)
    have he : (menuPairGraph D).Reachable p (menuPair i j hij.2.2.1) ↔
        (menuPairGraph D).Reachable p (menuPair j k hjk.2.2.1) :=
      ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
    simp only [U, dite_eq_left hij.2.2.1, dite_eq_left hjk.2.2.1, he]
  obtain ⟨z, hz⟩ := hd U hu
  obtain ⟨a, b, hab, hp⟩ := card_eq_two.mp p.property
  obtain ⟨c, d, hcd, hq⟩ := card_eq_two.mp q.property
  have ep : menuPair a b hab = p := Subtype.ext hp.symm
  have eq : menuPair c d hcd = q := Subtype.ext hq.symm
  have he := (hz a (mem_univ _) b (mem_univ _) hab).trans
    (hz c (mem_univ _) d (mem_univ _) hcd).symm
  simp [U, hab, hcd, ep, eq, hmiss] at he

/-- Conversely, binary reports identify the two orientations of each
pair in the potential. Each triple then identifies all three pair values. -/
theorem AllPairMenus.connects (hpair : AllPairMenus D) (hc : (menuPairGraph D).Connected)
    (hp : NoParallelChords F) : ConnectsChords F univ D := by
  classical
  intro U hU
  choose a b hab hrep using fun p : MenuPair I => card_eq_two.mp p.property
  let V := fun p => U (a p) (b p)
  have hsub {M : Finset I} {p : MenuPair I} (ht : p ∈ menuPairBlock M) : a p ∈ M ∧ b p ∈ M := by
    have hm : p.val ⊆ M := (mem_filter.mp ht).2
    simpa [hrep, insert_subset_iff] using hm
  have he (p q : MenuPair I) (ht : (menuPairGraph D).Adj p q) : V p = V q := by
    obtain ⟨m, hpm, hqm⟩ : ∃ m : ↥(menuTriples D), p ∈ menuPairBlock m.val ∧
        q ∈ menuPairBlock m.val := by
      rcases ht.2 with h | ⟨m, hq, hp⟩
      · exact h
      · exact ⟨m, hp, hq⟩
    obtain ⟨hm, hm'⟩ := mem_filter.mp m.property
    obtain ⟨h₁, h₂⟩ := hsub hpm
    obtain ⟨h₃, h₄⟩ := hsub hqm
    exact hU.within_triple hpair hp hm hm' h₁ h₂ h₃ h₄ (hab p) (hab q)
  have hconst (p q) : V p = V q := by
    obtain ⟨w⟩ := hc p q
    induction w with
    | nil => rfl
    | cons e _ ih => exact (he _ _ e).trans ih
  obtain ⟨z⟩ := hc.nonempty
  refine ⟨V z, fun i _ j _ hij => ?_⟩
  let p := menuPair i j hij
  refine Eq.trans ?_ (hconst p z)
  have ha : a p ∈ ({i, j} : Finset I) := by
    change a p ∈ p.val
    rw [hrep]
    simp
  have hb : b p ∈ ({i, j} : Finset I) := by
    change b p ∈ p.val
    rw [hrep]
    simp
  have hm := hab p
  have hsym := hU.symm hpair i j hij
  change U i j = U (a p) (b p)
  simp only [mem_insert, mem_singleton] at ha hb
  grind

section Finite

variable {n : ℕ} {D : Finset (Finset (Fin n))}

/-- A connected covering works unchanged for a configuration in which
several distinct pairs of points determine the same comparison line. -/
theorem universalPlanarMenus_of_cover (hpair : AllPairMenus D)
    (hc : (menuPairGraph D).Connected) : UniversalPlanarMenus D := by
  intro F root hf
  obtain ⟨G, hG, hp, g, hg, he⟩ := planarRankingExtension F root hf
  have hd := (hpair.connects hc hp).identifies root hG
  exact hd.of_embedding F root g hg he

/-- The complete criterion for lists of binary and ternary menus chosen
without reference to the feature locations. -/
theorem universalPlanarCriterion (hn : 2 ≤ n)
    (hs : ∀ M ∈ D, M.card = 2 ∨ M.card = 3) : UniversalPlanarCriterion D := by
  constructor
  · intro hd
    let r : RankingPair (Fin n) :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨hf, hp, _⟩ := dyadicParabolaGeneric n
    have hc := (hd _ r hf).connects hf hp hs
    exact ⟨hd.all_pairs hs, hc.pair_graph r hs⟩
  · exact fun h => universalPlanarMenus_of_cover h.1 h.2

end Finite

end PlanarMenus.Architecture.Readout
