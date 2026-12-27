module

public import PlanarMenus.Architecture.Readout.PlanarUniversalLower
import Mathlib.Tactic

/-! # Connected coverings of pairs by triples

We formalize the count in Chappelon, Knauer, Montejano and Ramírez
Alfonsín, *Connected Covering Numbers*, Theorem 3.2, using induction
in steps of four labels. The invariant starts from one reached pair.
Whenever a triple contains a reached pair, its other two pairs are
reached as well.

Given an old pair `x,y`, seven triples suffice to attach four new
labels `a,b,c,d` and reach all pairs on these six labels. For every
other old label `i`, two triples `abi,cdi` reach its four new pairs.
The step uses exactly half the number of added pairs.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset

variable {I : Type*} [DecidableEq I]

private def Spreads (D : Finset (Finset I)) (R : I → I → Prop) : Prop :=
  ∀ i j k, i ≠ j → ({i, j, k} : Finset I) ∈ D → R i j → R i k ∧ R j k

private def AllReached (S : Finset I) (R : I → I → Prop) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, R i j

private def PairGrowth (S : Finset I) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ D : Finset (Finset I), D.card ≤ S.card.choose 2 / 2 ∧
    ∀ R : I → I → Prop, (∀ i, R i i) → (∀ i j, R i j → R j i) →
      Spreads D R → R x y → AllReached S R

private theorem growth_two (S : Finset I) (hc : S.card = 2) : PairGrowth S := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hc
  refine ⟨x, by simp, y, by simp, hxy, ∅, by simp, ?_⟩
  intro R hr hs _ h i hi j hj
  simp only [mem_insert, mem_singleton] at hi hj
  grind

private theorem growth_three (S : Finset I) (hc : S.card = 3) : PairGrowth S := by
  obtain ⟨x, y, a, hxy, _, _, rfl⟩ := card_eq_three.mp hc
  refine ⟨x, by simp, y, by simp, hxy, {{x, y, a}}, ?_, ?_⟩
  · rw [card_singleton, hc]
    decide
  intro R hr hs ht h i hi j hj
  obtain ⟨hxa, hya⟩ := ht x y a hxy (by simp) h
  simp only [mem_insert, mem_singleton] at hi hj
  grind

private theorem growth_four (S : Finset I) (hc : S.card = 4) : PairGrowth S := by
  obtain ⟨x, y, a, b, hxy, _, _, hya, _, _, rfl⟩ := card_eq_four.mp hc
  let L : List (Finset I) := [{x, y, a}, {y, a, b}, {x, y, b}]
  refine ⟨x, by simp, y, by simp, hxy, L.toFinset, ?_, ?_⟩
  · rw [hc]
    exact (List.toFinset_card_le L).trans (by simp [L]; decide)
  intro R hr hs ht h i hi j hj
  obtain ⟨hxa, hya'⟩ := ht x y a hxy (by simp [L]) h
  obtain ⟨hyb, hab⟩ := ht y a b hya (by simp [L]) hya'
  have hxb := (ht x y b hxy (by simp [L]) h).1
  simp only [mem_insert, mem_singleton] at hi hj
  grind

private theorem growth_five (S : Finset I) (hc : S.card = 5) : PairGrowth S := by
  obtain ⟨c, T, _, rfl, hT⟩ := card_eq_succ.mp hc
  obtain ⟨x, y, a, b, hxy, _, _, hya, _, hab, rfl⟩ := card_eq_four.mp hT
  let L : List (Finset I) := [{x, y, a}, {y, a, b}, {x, y, c}, {a, b, c}, {x, y, b}]
  refine ⟨x, by simp, y, by simp, hxy, L.toFinset, ?_, ?_⟩
  · rw [hc]
    exact (List.toFinset_card_le L).trans (by simp [L]; decide)
  intro R hr hs ht h i hi j hj
  obtain ⟨hxa, hya'⟩ := ht x y a hxy (by simp [L]) h
  obtain ⟨hyb, hab'⟩ := ht y a b hya (by simp [L]) hya'
  obtain ⟨hxc, hyc⟩ := ht x y c hxy (by simp [L]) h
  obtain ⟨hac, hbc⟩ := ht a b c hab (by simp [L]) hab'
  have hxb := (ht x y b hxy (by simp [L]) h).1
  simp only [mem_insert, mem_singleton] at hi hj
  grind

private theorem extend_four {S : Finset I} {R : I → I → Prop}
    {a b c d : I} (hr : ∀ i, R i i) (hs : ∀ i j, R i j → R j i) (hS : AllReached S R)
    (cross : ∀ i ∈ S, R i a ∧ R i b ∧ R i c ∧ R i d)
    (hab : R a b) (hac : R a c) (had : R a d) (hbc : R b c) (hbd : R b d) (hcd : R c d) :
    AllReached (S ∪ {a, b, c, d}) R := by
  intro i hi j hj
  unfold AllReached at hS
  simp only [mem_union, mem_insert, mem_singleton] at hi hj
  grind

private theorem growth_cost (m : ℕ) (hm : 2 ≤ m) :
    m.choose 2 / 2 + 7 + (m - 2) + (m - 2) = (m + 4).choose 2 / 2 := by
  have rec₂ (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ' n 1]
    simp
  rw [rec₂ (m + 3), rec₂ (m + 2), rec₂ (m + 1), rec₂ m]
  omega

private theorem growth_step {S : Finset I} (hS : PairGrowth S) (hm : 2 ≤ S.card)
    {a b c d : I} (ha : a ∉ S) (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn : (S ∪ {a, b, c, d}).card = S.card + 4) : PairGrowth (S ∪ {a, b, c, d}) := by
  obtain ⟨x, hx, y, hy, hxy, D, hD, old⟩ := hS
  have hya : y ≠ a := fun h => ha (h ▸ hy)
  let L : List (Finset I) :=
    [{x, y, a}, {y, a, b}, {x, y, c}, {a, b, c}, {y, a, d}, {b, c, d}, {b, d, x}]
  let U := (S.erase x).erase y
  let A := U.image fun i => ({a, b, i} : Finset I)
  let B := U.image fun i => ({c, d, i} : Finset I)
  let E := D ∪ L.toFinset ∪ A ∪ B
  refine ⟨x, mem_union_left _ hx, y, mem_union_left _ hy, hxy, E, ?_, ?_⟩
  · have hU : U.card = S.card - 2 := by
      rw [show U = (S.erase x).erase y from rfl, card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩),
        card_erase_of_mem hx]
      omega
    have hL : L.toFinset.card ≤ 7 := List.toFinset_card_le L
    have hA : A.card ≤ S.card - 2 := card_image_le.trans_eq hU
    have hB : B.card ≤ S.card - 2 := card_image_le.trans_eq hU
    rw [hn, ← growth_cost S.card hm]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add hD hL)) hA)) hB)
  intro R hr hs ht h
  have hD' : D ⊆ E := fun _ ht => mem_union_left _ (mem_union_left _ (mem_union_left _ ht))
  have hL : L.toFinset ⊆ E :=
    fun _ ht => mem_union_left _ (mem_union_left _ (mem_union_right _ ht))
  have hs' : AllReached S R :=
    old R hr hs (fun i j k hij hijk => ht i j k hij (hD' hijk)) h
  obtain ⟨rxa, rya⟩ := ht x y a hxy (hL (by simp [L])) h
  obtain ⟨ryb, rab⟩ := ht y a b hya (hL (by simp [L])) rya
  obtain ⟨rxc, ryc⟩ := ht x y c hxy (hL (by simp [L])) h
  obtain ⟨rac, rbc⟩ := ht a b c hab (hL (by simp [L])) rab
  obtain ⟨ryd, rad⟩ := ht y a d hya (hL (by simp [L])) rya
  obtain ⟨rbd, rcd⟩ := ht b c d hbc (hL (by simp [L])) rbc
  obtain ⟨rbx, rdx⟩ := ht b d x hbd (hL (by simp [L])) rbd
  refine extend_four hr hs hs' ?_ rab rac rad rbc rbd rcd
  intro i hi
  by_cases hix : i = x
  · subst i
    exact ⟨rxa, hs b x rbx, rxc, hs d x rdx⟩
  by_cases hiy : i = y
  · subst i
    exact ⟨rya, ryb, ryc, ryd⟩
  have hi' : i ∈ U := mem_erase.mpr ⟨hiy, mem_erase.mpr ⟨hix, hi⟩⟩
  have ha' : ({a, b, i} : Finset I) ∈ A := mem_image.mpr ⟨i, hi', rfl⟩
  have hb' : ({c, d, i} : Finset I) ∈ B := mem_image.mpr ⟨i, hi', rfl⟩
  obtain ⟨rai, rbi⟩ := ht a b i hab (mem_union_left _ (mem_union_right _ ha')) rab
  obtain ⟨rci, rdi⟩ := ht c d i hcd (mem_union_right _ hb') rcd
  exact ⟨hs a i rai, hs b i rbi, hs c i rci, hs d i rdi⟩

private theorem pairGrowth (S : Finset I) : 2 ≤ S.card → PairGrowth S := by
  refine Finset.strongInductionOn S ?_
  intro S ih hn
  by_cases h : S.card < 6
  · have cases : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
    rcases cases with he | he | he | he
    · exact growth_two S he
    · exact growth_three S he
    · exact growth_four S he
    · exact growth_five S he
  obtain ⟨T, ht, hT⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  have hU : (S \ T).card = S.card - 4 := by rw [card_sdiff_of_subset ht, hT]
  have hss : S \ T ⊂ S :=
    ⟨sdiff_subset, fun h' => by have := card_le_card h'; omega⟩
  have hmin : 2 ≤ (S \ T).card := by omega
  have g := ih _ hss hmin
  have hall : S \ T ∪ T = S := sdiff_union_of_subset ht
  have he : (S \ T ∪ T).card = (S \ T).card + 4 := by rw [hall]; omega
  obtain ⟨a, b, c, d, hab, _, _, hbc, hbd, hcd, rfl⟩ := card_eq_four.mp hT
  exact hall ▸ growth_step g hmin (by simp) hab hbc hbd hcd he

/-- Exact connected-covering count for triples on any finite set.
The proof also covers the two-label case with no triples. -/
theorem menuPairCoverBudget (I : Type*) [DecidableEq I] [Fintype I]
    (hn : 2 ≤ Fintype.card I) : MenuPairCoverBudget I := by
  refine ⟨fun _ => menuPairCover_lower, ?_⟩
  obtain ⟨x, _, y, _, hxy, D, hD, spans⟩ :=
    pairGrowth (univ : Finset I) (by rwa [card_univ])
  let E := menuTriples D
  let p := menuPair x y hxy
  let R (i j : I) := ∀ hij, (menuPairGraph E).Reachable p (menuPair i j hij)
  have he : ∀ M ∈ E, M.card = 3 := fun _ hm => (mem_filter.mp hm).2
  have href : ∀ i, R i i := fun _ hii => (hii rfl).elim
  have hsym : ∀ i j, R i j → R j i := by
    intro i j h hji
    rw [show menuPair j i hji = menuPair i j hji.symm from Subtype.ext (pair_comm _ _)]
    exact h _
  have hstep : Spreads D R := by
    intro i j k hij hm hr
    by_cases hik : i = k
    · subst k
      exact ⟨href i, hsym i j hr⟩
    by_cases hjk : j = k
    · subst k
      exact ⟨hr, href j⟩
    have hm' : ({i, j, k} : Finset I) ∈ E :=
      mem_filter.mpr ⟨hm, card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩⟩
    have hp : (menuPair i j hij).val ⊆ ({i, j, k} : Finset I) := by
      simp [menuPair, insert_subset_iff]
    have hsize : ∀ M ∈ E, M.card = 2 ∨ M.card = 3 := fun M h => Or.inr (he M h)
    constructor
    · intro h
      exact (hr hij).trans (menuPairGraph_reachable hsize hm' hp (by
        simp [menuPair, insert_subset_iff]))
    · intro h
      exact (hr hij).trans (menuPairGraph_reachable hsize hm' hp (by
        simp [menuPair]))
  have full := spans R href hsym hstep (fun _ => SimpleGraph.Reachable.rfl)
  have reach (q : MenuPair I) : (menuPairGraph E).Reachable p q := by
    obtain ⟨i, j, hij, h⟩ := card_eq_two.mp q.property
    rw [show q = menuPair i j hij from Subtype.ext h]
    exact full i (mem_univ _) j (mem_univ _) hij
  have hc : (menuPairGraph E).Connected := by
    have : Nonempty (MenuPair I) := ⟨p⟩
    exact ⟨fun i j => (reach i).symm.trans (reach j)⟩
  refine ⟨E, he, hc, le_antisymm ?_ ?_⟩
  · rw [card_univ] at hD
    exact (card_filter_le _ _).trans hD
  · exact (menuPairCover_lower hc).trans (card_filter_le _ _)

end PlanarMenus.Architecture.Readout
