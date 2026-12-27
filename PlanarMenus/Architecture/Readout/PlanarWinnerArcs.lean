module

public import PlanarMenus.Architecture.Readout.PlanarMenuGeometryStatement
public import PlanarMenus.Architecture.Readout.PlanarArcDesign
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic

/-! # Intersections of comparison semicircles

On the two ordered copies of the projective cut set, a comparison starting
on the first copy is a final interval there and an initial interval on the
other copy. In a nonempty intersection only two extreme starts matter.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open PlanarMenus.Foundations.Choice PlanarMenus.Foundations.Probability

variable {α β I ι : Type*} [LinearOrder α]

/-- Which half of a comparison line contains a sector. -/
theorem mem_rayHalf (b s : Bool) (t u : α) :
    toLex (s, u) ∈ rayHalf (toLex (b, t)) ↔
      if s = b then t ≤ u else u < t := by
  cases b <;> cases s <;>
    simp [rayHalf, sectorArc, oppositeRay, Prod.Lex.toLex_le_toLex,
      Prod.Lex.toLex_lt_toLex]

omit [LinearOrder α] in
@[simp]
theorem oppositeRay_oppositeRay (r : Bool ×ₗ α) : oppositeRay (oppositeRay r) = r := by
  simp [oppositeRay]

theorem rayHalf_oppositeRay (r : Bool ×ₗ α) : rayHalf (oppositeRay r) = (rayHalf r)ᶜ := by
  obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective r
  ext x
  obtain ⟨⟨s, u⟩, rfl⟩ := toLex.surjective x
  cases b <;> cases s <;> simp [oppositeRay, mem_rayHalf]

theorem rayHalf_inter_same (b : Bool) {lo hi : α} (h : lo ≤ hi) :
    rayHalf (toLex (b, hi)) ∩ rayHalf (toLex (b, lo)) =
      sectorArc (toLex (b, hi)) (oppositeRay (toLex (b, lo))) := by
  ext x
  obtain ⟨⟨s, u⟩, rfl⟩ := toLex.surjective x
  cases b <;> cases s <;>
    simp [mem_rayHalf, sectorArc, oppositeRay, Prod.Lex.toLex_le_toLex,
      Prod.Lex.toLex_lt_toLex, show ¬true < false by decide] <;> grind

theorem rayHalf_inter_different (b : Bool) {lo hi : α} (h : lo < hi) :
    rayHalf (toLex (b, lo)) ∩ rayHalf (toLex (!b, hi)) =
      sectorArc (toLex (b, lo)) (oppositeRay (toLex (!b, hi))) := by
  ext x
  obtain ⟨⟨s, u⟩, rfl⟩ := toLex.surjective x
  cases b <;> cases s <;>
    simp [mem_rayHalf, sectorArc, oppositeRay, Prod.Lex.toLex_le_toLex,
      Prod.Lex.toLex_lt_toLex, h.le, show ¬true < false by decide] <;> grind

/-- When all comparisons start on one side, the last and first starts
give the two active inequalities. -/
private theorem rayHalf_one_side [Finite β] [Nonempty β] (r : β → Bool ×ₗ α)
    (b : Bool) (hb : ∀ j, (ofLex (r j)).1 = b) :
    ∃ p q, {x | ∀ j, x ∈ rayHalf (r j)} = rayHalf (r p) ∩ rayHalf (r q) ∧
      rayHalf (r p) ∩ rayHalf (r q) = sectorArc (r p) (oppositeRay (r q)) := by
  let t (j : β) := (ofLex (r j)).2
  have hr (j : β) : r j = toLex (b, t j) := by simp [← hb j, t]
  obtain ⟨p, _, hp⟩ := Set.exists_max_image Set.univ t (Set.toFinite _) Set.univ_nonempty
  obtain ⟨q, _, hq⟩ := Set.exists_min_image Set.univ t (Set.toFinite _) Set.univ_nonempty
  refine ⟨p, q, Set.Subset.antisymm (fun _ hx => ⟨hx p, hx q⟩) ?_, ?_⟩
  · rintro x ⟨xp, xq⟩ j
    obtain ⟨⟨s, u⟩, rfl⟩ := toLex.surjective x
    rw [hr p, mem_rayHalf] at xp
    rw [hr q, mem_rayHalf] at xq
    rw [hr j, mem_rayHalf]
    by_cases hs : s = b
    · simp only [ite_eq_left hs] at xp ⊢
      exact (hp j trivial).trans xp
    · simp only [ite_eq_right hs] at xq ⊢
      exact xq.trans_le (hq j trivial)
  · rw [hr p, hr q]
    exact rayHalf_inter_same b (hq p trivial)

private theorem bool_eq_other {a b : Bool} (h : a ≠ b) : a = (!b) := by
  cases a <;> cases b <;> simp_all

/-- A feasible sector orders starts on its own side below every start
on the opposite side. The extreme starts on each side bound a single arc. -/
private theorem rayHalf_two_sides [Finite β] (r : β → Bool ×ₗ α)
    (b : Bool) (v : α) (hv : ∀ j, toLex (b, v) ∈ rayHalf (r j))
    (hb : ∃ j, (ofLex (r j)).1 = b) (hc : ∃ j, (ofLex (r j)).1 ≠ b) :
    ∃ p q, {x | ∀ j, x ∈ rayHalf (r j)} = rayHalf (r p) ∩ rayHalf (r q) ∧
      rayHalf (r p) ∩ rayHalf (r q) = sectorArc (r p) (oppositeRay (r q)) := by
  let t (j : β) := (ofLex (r j)).2
  let a (j : β) := (ofLex (r j)).1
  have same (j : β) (hj : a j = b) : r j = toLex (b, t j) := by simp [← hj, a, t]
  have other (j : β) (hj : a j ≠ b) : r j = toLex (!b, t j) := by
    have h : (!b) = a j := (bool_eq_other hj).symm
    rw [h]
    simp [a, t]
  obtain ⟨p, hp, hmax⟩ :=
    Set.exists_max_image {j | a j = b} t (Set.toFinite _) hb
  obtain ⟨q, hq, hmin⟩ :=
    Set.exists_min_image {j | a j ≠ b} t (Set.toFinite _) hc
  have hpv := hv p
  have hqv := hv q
  rw [same p hp, mem_rayHalf, ite_eq_left rfl] at hpv
  rw [other q hq, mem_rayHalf, ite_eq_right (by cases b <;> decide)] at hqv
  have hpq := hpv.trans_lt hqv
  refine ⟨p, q, Set.Subset.antisymm (fun _ hx => ⟨hx p, hx q⟩) ?_, ?_⟩
  · rintro x ⟨xp, xq⟩ j
    obtain ⟨⟨s, u⟩, rfl⟩ := toLex.surjective x
    rw [same p hp, mem_rayHalf] at xp
    rw [other q hq, mem_rayHalf] at xq
    have hs : s = b := by
      by_contra h
      have h' : s = (!b) := bool_eq_other h
      rw [ite_eq_right h] at xp
      rw [ite_eq_left h'] at xq
      exact (not_lt_of_ge xq) (xp.trans hpq)
    subst s
    rw [ite_eq_left rfl] at xp
    rw [ite_eq_right (by cases b <;> decide)] at xq
    by_cases hj : a j = b
    · rw [same j hj, mem_rayHalf, ite_eq_left rfl]
      exact (hmax j hj).trans xp
    · rw [other j hj, mem_rayHalf, ite_eq_right (by cases b <;> decide)]
      exact xq.trans_le (hmin j hj)
  · rw [same p hp, other q hq]
    exact rayHalf_inter_different b hpq

/-- Any nonempty intersection of a nonempty finite family of winning
semicircles is one arc, equal to the intersection of two family members. -/
theorem rayHalf_intersection [Finite β] [Nonempty β] (r : β → Bool ×ₗ α)
    (h : ∃ x, ∀ j, x ∈ rayHalf (r j)) :
    ∃ p q, {x | ∀ j, x ∈ rayHalf (r j)} = rayHalf (r p) ∩ rayHalf (r q) ∧
      rayHalf (r p) ∩ rayHalf (r q) = sectorArc (r p) (oppositeRay (r q)) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨⟨b, v⟩, rfl⟩ := toLex.surjective x
  by_cases hb : ∃ j, (ofLex (r j)).1 = b
  · by_cases hc : ∃ j, (ofLex (r j)).1 ≠ b
    · exact rayHalf_two_sides r b v hx hb hc
    · push Not at hc
      exact rayHalf_one_side r b hc
  · push Not at hb
    refine rayHalf_one_side r (!b) ?_
    intro j
    exact bool_eq_other (hb j)
variable {F : I → ℝ × ℝ} {root : RankingPair I}

/-- The sector definition of a menu winner agrees with strict maximization
at every direction realizing the sector. -/
theorem PlanarRepresents.wins_iff {x : PlanarSector F root} {w : ℝ × ℝ}
    (hx : PlanarRepresents F root x w) (S : Set I) (i : I) :
    x ∈ planarSectorWins F root S i ↔ StrictWinnerOn S (planarScore F w) i := by
  constructor
  · exact fun h => ⟨h.1, fun j hj hne => (hx ⟨(i, j), hne.symm⟩).mpr (h.2 j hj hne)⟩
  · exact fun h => ⟨h.1, fun j hj hne => (hx ⟨(i, j), hne.symm⟩).mp (h.2 j hj hne)⟩

theorem planarSectorWins_triple (F : I → ℝ × ℝ) (root : RankingPair I)
    {i j k : I} (hj : j ≠ i) (hk : k ≠ i) :
    planarSectorWins F root {i, j, k} i =
      rayHalf (planarRay F root ⟨(i, j), hj.symm⟩) ∩
        rayHalf (planarRay F root ⟨(i, k), hk.symm⟩) := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.2 j (by simp) hj, hx.2 k (by simp) hk⟩
  · intro hx
    refine ⟨by simp, ?_⟩
    intro y hy h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact False.elim (h rfl)
    · exact hx.1
    · exact hx.2

/-- Restricting to binary and ternary scalar reports loses no nonempty
winner event. The theorem includes coincident cuts and collinear points. -/
theorem planarWinnerReduction [Finite I] (F : I → ℝ × ℝ) (root : RankingPair I) :
    PlanarWinnerReduction F root := by
  intro S i hs h
  obtain ⟨x, hx⟩ := h
  let J := {j : I // j ∈ S ∧ j ≠ i}
  obtain ⟨j, hj, hji⟩ := hs.exists_ne i
  have : Nonempty J := ⟨⟨j, hj, hji⟩⟩
  let r (j : J) := planarRay F root ⟨(i, j.val), j.property.2.symm⟩
  have hw : planarSectorWins F root S i = {y | ∀ j : J, y ∈ rayHalf (r j)} := by
    ext y
    exact ⟨fun hy j => hy.2 j j.property.1 j.property.2,
      fun hy => ⟨hx.1, fun k hk hki => hy ⟨k, hk, hki⟩⟩⟩
  obtain ⟨p, q, hpq, harc⟩ := rayHalf_intersection r ⟨x, fun k => hx.2 k k.2.1 k.2.2⟩
  refine ⟨p, q, p.property.2, q.property.2, p.property.1, q.property.1, ?_,
    hw.trans (hpq.trans harc)⟩
  rw [planarSectorWins_triple F root p.property.2 q.property.2]
  exact hw.trans hpq

theorem planarSectorWins_arc [Finite I] (F : I → ℝ × ℝ) (root : RankingPair I)
    {S : Set I} (hs : S.Nontrivial) (i : I) :
    ∃ a b, planarSectorWins F root S i = sectorArc a b := by
  rcases (planarSectorWins F root S i).eq_empty_or_nonempty with h | h
  · exact ⟨planarRay F root root, planarRay F root root, by simp [h, sectorArc]⟩
  · obtain ⟨_, _, _, _, _, _, _, he⟩ := planarWinnerReduction F root S i hs h
    exact ⟨_, _, he⟩

variable [Fintype I] [DecidableEq I]

/-- The exact endpoint criterion for scalar reports. Together with
strict sector realization this tests all ranking laws for the given rows. -/
theorem planarReportCriterion (F : I → ℝ × ℝ) (root : RankingPair I) (S : ι → Set I)
    (i : ι → I) (hs : ∀ k, (S k).Nontrivial) : PlanarReportCriterion F root S i := by
  classical
  choose a b hab using fun k => planarSectorWins_arc F root (hs k) (i k)
  have : Nonempty (PlanarSector F root) := ⟨planarRay F root root⟩
  refine ⟨a, b, hab, ?_⟩
  simp only [hab]
  exact arcsIdentify_iff_connected a b

end PlanarMenus.Architecture.Readout
