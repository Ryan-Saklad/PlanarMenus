module

public import PlanarMenus.Architecture.Readout.PlanarSmallGraphStatement
public import PlanarMenus.Architecture.Readout.PlanarArcVariation
public import PlanarMenus.Architecture.Readout.PlanarTurn
import Mathlib.Tactic

/-! # Short paths between winner-arc endpoints

Two comparison starts with the same winning item can be linked in
two steps by one ternary and one binary report. For different winners
the comparison between them gives a short route unless their order
reverses in one particular direction. For consecutive sectors the new
boundary then is that comparison itself. For arbitrary sectors, first
take a single binary step to the opposite boundary and use transitivity
of the order there.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset SimpleGraph PlanarMenus.Foundations.Probability

variable {I α : Type*} [LinearOrder α]

theorem opposite_mem_rayHalf (x y : Bool ×ₗ α) :
    oppositeRay x ∈ rayHalf y ↔ x ∉ rayHalf y := by
  obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨c, u⟩, rfl⟩ := toLex.surjective y
  cases b <;> cases c <;> simp [oppositeRay, mem_rayHalf]

theorem eq_of_mutual_rayHalf {x y : Bool ×ₗ α} (hx : x ∈ rayHalf y)
    (hy : y ∈ rayHalf x) : x = y := by
  obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨c, u⟩, rfl⟩ := toLex.surjective y
  rw [mem_rayHalf] at hx hy
  by_cases h : b = c
  · subst c
    rw [ite_eq_left rfl] at hx hy
    rw [le_antisymm hx hy]
  rw [ite_eq_right h] at hx
  rw [ite_eq_right (Ne.symm h)] at hy
  exact (lt_asymm hx hy).elim

/-- The first transition from outside to inside an arc must be at its start. -/
theorem sectorArc_enter {a b x y : α} (hxy : sectorArc x y = {x})
    (hx : x ∉ sectorArc a b) (hy : y ∈ sectorArc a b) : y = a := by
  by_contra h
  have hax : a ≠ x := by
    intro e
    subst x
    unfold sectorArc at hx hy
    split_ifs at hx hy <;> simp only [Set.mem_Ico, Set.mem_union, Set.mem_Ici,
      Set.mem_Iio] at hx hy <;> grind
  have hout : a ∉ sectorArc x y := by rw [hxy]; exact hax
  unfold sectorArc at hx hy hout
  split_ifs at hx hy hout <;> simp only [Set.mem_Ico, Set.mem_union, Set.mem_Ici,
    Set.mem_Iio] at hx hy hout <;> grind

private theorem two_or_three [DecidableEq I] {i j k : I} (hij : i ≠ j) :
    ({i, j, k} : Finset I).card = 2 ∨ ({i, j, k} : Finset I).card = 3 := by
  have hle : 1 < ({i, j, k} : Finset I).card :=
    one_lt_card.mpr ⟨i, by simp, j, by simp, hij⟩
  have hup : ({i, j, k} : Finset I).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans_eq (by simp)) _)
  omega

variable (F : I → ℝ × ℝ) (root : RankingPair I)

private theorem small_edge {x y : PlanarSector F root} {i j k : I}
    (hij : i ≠ j) (he : planarSectorWins F root {i, j, k} i = sectorArc x y) :
    (planarSmallGraph F root).edist x y ≤ 1 := by
  classical
  by_cases h : x = y
  · simp [h]
  let e : PlanarSmallIndex F root :=
    ⟨(x, y), {i, j, k}, i, two_or_three hij, by simp, by simpa using he⟩
  exact edist_le_one_iff_adj_or_eq.mpr (Or.inl ⟨h, Or.inl ⟨e, rfl, rfl⟩⟩)

theorem planarSmall_binary (hf : Function.Injective F) (x : PlanarSector F root) :
    (planarSmallGraph F root).edist x (oppositeRay x) ≤ 1 := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := planarRay_surjective F root hf x
  change i ≠ j at hij
  refine small_edge F root (k := j) hij ?_
  rw [planarSectorWins_triple F root hij.symm hij.symm, Set.inter_self]
  rfl

/-- At this boundary the given item begins to beat some other item. -/
private def StartsComparison (i : I) (x : PlanarSector F root) : Prop :=
  ∃ (j : I) (h : i ≠ j), x = planarRay F root ⟨(i, j), h⟩

variable {F root} {x y : PlanarSector F root} {i j : I}

private theorem shared_turn (hx : StartsComparison F root i x)
    (hy : StartsComparison F root i y) (h : oppositeRay y ∈ rayHalf x) :
    (planarSmallGraph F root).edist x (oppositeRay y) ≤ 1 := by
  obtain ⟨j, hij, h₁⟩ := hx
  obtain ⟨k, hik, h₂⟩ := hy
  refine small_edge F root (k := k) hij ?_
  rw [planarSectorWins_triple F root hij.symm hik.symm, ← h₁, ← h₂,
    ← rayHalf_inter_opposite h, oppositeRay_oppositeRay]

private theorem shared_direct (hf : Function.Injective F) (hx : StartsComparison F root i x)
    (hy : StartsComparison F root i y) (h : x ∈ rayHalf y) :
    (planarSmallGraph F root).edist x (oppositeRay y) ≤ 1 := by
  by_cases he : x = y
  · subst y
    exact planarSmall_binary F root hf x
  exact shared_turn hx hy ((opposite_mem_rayHalf _ _).mpr
    (fun hyx => he (eq_of_mutual_rayHalf h hyx)))

private theorem shared_two (hf : Function.Injective F) (hx : StartsComparison F root i x)
    (hy : StartsComparison F root i y) : (planarSmallGraph F root).edist x y ≤ 2 := by
  by_cases h : x ∈ rayHalf y
  · have hb := planarSmall_binary F root hf y
    rw [SimpleGraph.edist_comm] at hb
    exact SimpleGraph.edist_triangle.trans
      ((add_le_add (shared_direct hf hx hy h) hb).trans_eq one_add_one_eq_two)
  have ht := shared_turn hy hx ((opposite_mem_rayHalf _ _).mpr h)
  rw [SimpleGraph.edist_comm] at ht
  exact SimpleGraph.edist_triangle.trans
    ((add_le_add (planarSmall_binary F root hf x) ht).trans_eq one_add_one_eq_two)

private theorem via_comparison (hf : Function.Injective F)
    (hx : StartsComparison F root i x) (hy : StartsComparison F root j y)
    (hij : i ≠ j) (h : x ∈ rayHalf (planarRay F root ⟨(i, j), hij⟩) ∨
      y ∉ rayHalf (planarRay F root ⟨(i, j), hij⟩)) :
    (planarSmallGraph F root).edist x y ≤ 3 := by
  let s := planarRay F root ⟨(i, j), hij⟩
  have hi : StartsComparison F root i s := ⟨j, hij, rfl⟩
  have hj : StartsComparison F root j (oppositeRay s) :=
    ⟨i, hij.symm, (planarRay_reverse F root hf ⟨(i, j), hij⟩).symm⟩
  rcases h with h | h
  · exact SimpleGraph.edist_triangle.trans
      ((add_le_add (shared_direct hf hx hi h) (shared_two hf hj hy)).trans_eq (by norm_num))
  have hy' := shared_direct hf hy hj (by rw [rayHalf_oppositeRay]; exact h)
  rw [oppositeRay_oppositeRay, SimpleGraph.edist_comm] at hy'
  exact SimpleGraph.edist_triangle.trans
    ((add_le_add (shared_two hf hx hi) hy').trans_eq (by norm_num))

/-- Consecutive boundaries require at most three reports. Crossing
into the comparison half-circle makes the new endpoint that comparison. -/
theorem planarSmall_neighbour (hf : Function.Injective F) (hxy : sectorArc x y = {x}) :
    (planarSmallGraph F root).edist x y ≤ 3 := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, h₁⟩ := planarRay_surjective F root hf x
  obtain ⟨⟨⟨k, l⟩, hkl⟩, h₂⟩ := planarRay_surjective F root hf y
  have hx : StartsComparison F root i x := ⟨j, hij, h₁.symm⟩
  have hy : StartsComparison F root k y := ⟨l, hkl, h₂.symm⟩
  by_cases hik : i = k
  · subst k
    exact (shared_two hf hx hy).trans (by norm_num)
  let s := planarRay F root ⟨(i, k), hik⟩
  by_cases h : x ∈ rayHalf s ∨ y ∉ rayHalf s
  · exact via_comparison hf hx hy hik h
  push Not at h
  have hs : y = s := sectorArc_enter hxy h.1 h.2
  rw [hs]
  exact (shared_two hf hx (show StartsComparison F root i s from ⟨k, hik, rfl⟩)).trans
    (by norm_num)

section Finite

variable [Finite I]

/-- For arbitrary endpoints the hard case can be resolved by taking
one binary step and using transitivity of the strict ranking. -/
theorem planarSmall_global (hf : Function.Injective F) (x y : PlanarSector F root) :
    (planarSmallGraph F root).edist x y ≤ 4 := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, h₁⟩ := planarRay_surjective F root hf x
  obtain ⟨⟨⟨k, l⟩, hkl⟩, h₂⟩ := planarRay_surjective F root hf y
  change k ≠ l at hkl
  have hx : StartsComparison F root i x := ⟨j, hij, h₁.symm⟩
  have hy : StartsComparison F root k y := ⟨l, hkl, h₂.symm⟩
  by_cases hik : i = k
  · subst k
    exact (shared_two hf hx hy).trans (by norm_num)
  let s := planarRay F root ⟨(i, k), hik⟩
  by_cases h : x ∈ rayHalf s ∨ y ∉ rayHalf s
  · exact (via_comparison hf hx hy hik h).trans (by norm_num)
  push Not at h
  obtain ⟨w, _, hw⟩ := planarSector_realized F root hf y
  have hki : planarScore F w k < planarScore F w i := (hw ⟨(i, k), hik⟩).mpr h.2
  have hself (r : PlanarSector F root) : r ∈ rayHalf r := by
    obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective r
    simp [mem_rayHalf]
  have hlk : planarScore F w l < planarScore F w k :=
    (hw ⟨(k, l), hkl⟩).mpr (by rw [h₂]; exact hself _)
  have hli := hlk.trans hki
  have hil : i ≠ l := by
    intro he
    rw [he] at hli
    exact hli.false
  have hnew : y ∈ rayHalf (planarRay F root ⟨(i, l), hil⟩) :=
    (hw ⟨(i, l), hil⟩).mp hli
  have hy' : StartsComparison F root l (oppositeRay y) := by
    refine ⟨k, hkl.symm, ?_⟩
    exact (congrArg oppositeRay h₂.symm).trans (planarRay_reverse F root hf ⟨(k, l), hkl⟩).symm
  have hshort := via_comparison hf hx hy' hil
    (Or.inr (fun hmem => (opposite_mem_rayHalf _ _).mp hmem hnew))
  have hb := planarSmall_binary F root hf y
  rw [SimpleGraph.edist_comm] at hb
  exact SimpleGraph.edist_triangle.trans ((add_le_add hshort hb).trans_eq (by norm_num))

theorem planarSmall_connected (root : RankingPair I) (hf : Function.Injective F) :
    (planarSmallGraph F root).Connected := by
  have : Nonempty (PlanarSector F root) := ⟨planarRay F root root⟩
  refine ⟨fun x y => reachable_of_edist_ne_top ?_⟩
  exact (lt_of_le_of_lt (planarSmall_global hf x y) (ENat.natCast_lt_top 4)).ne

end Finite

variable [Fintype I] [DecidableEq I]

theorem smallMenuError_iff_arc (F : I → ℝ × ℝ) (root : RankingPair I)
    (p q : PlanarSector F root → ℝ) (ε : ℝ) :
    SmallMenuErrorLE F root p q ε ↔
      ArcErrorLE (fun e : PlanarSmallIndex F root => e.1.1) (fun e => e.1.2) p q ε := by
  constructor
  · intro h e
    obtain ⟨S, i, hS, hi, he⟩ := e.property
    rw [← he]
    exact h S hS i hi
  · intro h S hS i hi
    obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have hn : (S : Set I).Nontrivial := ⟨j, hj, k, hk, hjk⟩
    obtain ⟨a, b, he⟩ := planarSectorWins_arc F root hn i
    rw [he]
    exact h ⟨(a, b), S, i, hS, hi, he⟩

theorem smallMenuError_iff_all (F : I → ℝ × ℝ) (root : RankingPair I)
    (p q : PlanarSector F root → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    SmallMenuErrorLE F root p q ε ↔ AllMenuErrorLE F root p q ε := by
  constructor
  · intro h S hS i _
    rcases (planarSectorWins F root S i).eq_empty_or_nonempty with he | he
    · simpa only [he, eventMass_empty, sub_zero, abs_zero] using hε
    obtain ⟨j, k, hj, _, _, _, eq, _⟩ := planarWinnerReduction F root S i hS he
    rw [eq]
    simpa using h {i, j, k} (two_or_three hj.symm) i (by simp)
  · intro h S hS i hi
    obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp (by omega : 1 < S.card)
    exact h S ⟨j, hj, k, hk, hjk⟩ i hi

theorem planarSmallAccuracy (root : RankingPair I) (hf : Function.Injective F) :
    PlanarSmallAccuracy F root := by
  have hline : 0 < Fintype.card (PlanarLine F root) :=
    Fintype.card_pos_iff.mpr ⟨⟨_, root, rfl⟩⟩
  have : Nontrivial (PlanarSector F root) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, card_planarSector]
    omega
  let G := planarSmallGraph F root
  have hc := planarSmall_connected root hf
  have hglobal (x y : PlanarSector F root) : G.dist x y ≤ 4 := by
    exact_mod_cast natCast_dist_le_edist.trans (planarSmall_global hf x y)
  have hlocal (x : PlanarSector F root) : G.dist x (sectorNext x) ≤ 3 := by
    exact_mod_cast natCast_dist_le_edist.trans (planarSmall_neighbour hf (sectorArc_next x))
  have hosc := sectorVariationModulus (fun e : PlanarSmallIndex F root => e.1.1)
    (fun e => e.1.2) hc
  refine ⟨hc, hglobal, hlocal, ?_, ?_, fun ε hε =>
    ⟨fun p q => smallMenuError_iff_all F root p q hε, ?_⟩⟩
  · have h := half_card_le_sectorVariationFactor hc (by
      rw [card_planarSector]
      exact even_two_mul _)
    rw [card_planarSector] at h
    push_cast at h
    linarith
  · have hsum : (∑ x, (G.dist x (sectorNext x) : ℝ)) ≤
        ∑ _ : PlanarSector F root, (3 : ℝ) :=
      sum_le_sum fun x _ => by exact_mod_cast hlocal x
    refine (sectorVariationFactor_le_dist_sum hc).trans ?_
    rw [sum_const, card_univ, card_planarSector, nsmul_eq_mul] at hsum
    push_cast at hsum
    change (∑ x, (G.dist x (sectorNext x) : ℝ)) / 2 ≤ 3 * (Fintype.card (PlanarLine F root) : ℝ)
    linarith
  · simp only [smallMenuError_iff_arc]
    exact hosc.2.2.2 ε hε

end PlanarMenus.Architecture.Readout
