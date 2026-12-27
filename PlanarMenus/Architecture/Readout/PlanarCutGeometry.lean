module

public import PlanarMenus.Architecture.Readout.PlanarMenuGeometryStatement
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic

/-! # Projective chart of a finite planar arrangement

For a nonzero reference chord (a,b), write a direction as the product of
a scalar and (a−bz,b+az). The sign of this scalar selects the half-turn.
Its magnitude does not affect a strict comparison. Each gap between
projective cuts contains a real value of z.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

noncomputable section

variable {I : Type*} (F : I → ℝ × ℝ) (root : RankingPair I)

@[simp]
theorem planarSlope_self : planarSlope F root root = 0 := by
  simp [planarSlope, mul_comm]

@[simp]
theorem planarCut_self : planarCut F root root = ⊥ := by
  simp [planarCut]

theorem planarOffset_self_pos (hf : Function.Injective F) : 0 < planarOffset F root root := by
  have hne : rankingDelta F root ≠ 0 := sub_ne_zero.mpr (hf.ne root.property)
  have hor : (rankingDelta F root).1 ≠ 0 ∨ (rankingDelta F root).2 ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  unfold planarOffset
  rcases hor with h | h
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

theorem planarOffset_ne_zero (hf : Function.Injective F) {e : RankingPair I}
    (he : planarSlope F root e = 0) : planarOffset F root e ≠ 0 := by
  have heq : planarOffset F root e ^ 2 + planarSlope F root e ^ 2 =
      planarOffset F root root * planarOffset F e e := by
    unfold planarOffset planarSlope
    ring
  intro h
  have hpos := mul_pos (planarOffset_self_pos F root hf) (planarOffset_self_pos F e hf)
  rw [← heq, he, h] at hpos
  simp at hpos

private theorem cut_eq_iff {c d u v : ℝ} (hd : d = 0 → c ≠ 0) (hv : v = 0 → u ≠ 0) :
    (if d = 0 then ⊥ else ↑(-c/d) : WithBot ℝ) =
      (if v = 0 then ⊥ else ↑(-u/v) : WithBot ℝ) ↔ c*v - d*u = 0 := by
  by_cases d0 : d = 0
  · by_cases v0 : v = 0
    · simp [d0, v0]
    · simp [d0, v0, hd d0]
  · by_cases v0 : v = 0
    · simp [d0, v0, hv v0]
    · simp only [ite_eq_right d0, ite_eq_right v0, WithBot.coe_inj, div_eq_div_iff d0 v0]
      constructor <;> intro h <;> linarith only [h]

/-- The chart records the geometric line of indifference exactly. -/
theorem planarCut_eq_iff (hf : Function.Injective F) (e f : RankingPair I) :
    planarCut F root e = planarCut F root f ↔ planarSlope F e f = 0 := by
  have heq :
      planarOffset F root e * planarSlope F root f -
        planarSlope F root e * planarOffset F root f =
        planarOffset F root root * planarSlope F e f := by
    unfold planarOffset planarSlope
    ring
  unfold planarCut
  rw [cut_eq_iff (planarOffset_ne_zero F root hf) (planarOffset_ne_zero F root hf),
    heq, mul_eq_zero, or_iff_right (planarOffset_self_pos F root hf).ne']

/-- Reversing a comparison flips the winning half-turn. -/
theorem planarRay_reverse (hf : Function.Injective F) (e : RankingPair I) :
    planarRay F root ⟨(e.1.2, e.1.1), e.2.symm⟩ = oppositeRay (planarRay F root e) := by
  let f : RankingPair I := ⟨(e.1.2, e.1.1), e.2.symm⟩
  have hrev : rankingDelta F f = -rankingDelta F e := by simp [rankingDelta, f]
  have hc : planarOffset F root f = -planarOffset F root e := by
    unfold planarOffset
    rw [hrev]
    simp
    ring
  have hd : planarSlope F root f = -planarSlope F root e := by
    unfold planarSlope
    rw [hrev]
    simp
    ring
  have ht : planarCut F root f = planarCut F root e := by
    rw [planarCut_eq_iff F root hf]
    unfold planarSlope
    rw [hrev]
    simp
    ring
  change planarRay F root f = _
  apply congrArg toLex
  refine Prod.ext ?_ (Subtype.ext ht)
  simp only [planarRay, ofLex_toLex, hd, hc, neg_eq_zero, neg_neg_iff_pos]
  by_cases h : planarSlope F root e = 0
  · rcases lt_or_gt_of_ne (planarOffset_ne_zero F root hf h) with h' | h' <;>
      simp [h, h', h'.not_gt]
  · rcases lt_or_gt_of_ne h with h' | h' <;> simp [h, h', h'.not_gt]

/-- Every oriented boundary occurs as the start of a comparison. -/
theorem planarRay_surjective (hf : Function.Injective F) :
    Function.Surjective (planarRay F root) := by
  intro r
  obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective r
  obtain ⟨u, e, rfl⟩ := t
  let g := (ofLex (planarRay F root e)).1
  by_cases h : g = b
  · exact ⟨e, congrArg toLex (Prod.ext h rfl)⟩
  · refine ⟨⟨(e.1.2, e.1.1), e.2.symm⟩, ?_⟩
    rw [planarRay_reverse F root hf]
    have h' : (!g) = b := by revert h; generalize g = a; cases a <;> cases b <;> simp
    exact congrArg toLex (Prod.ext h' rfl)

/-- The value z is strictly inside the projective gap following t. -/
def PlanarGap (t : PlanarLine F root) (z : ℝ) : Prop :=
  ∀ e, if planarCut F root e ≤ t.val then planarCut F root e < ↑z
       else (↑z : WithBot ℝ) < planarCut F root e

variable [Finite I]

/-- A strict projective coordinate belongs to the gap starting at the
last smaller cut. The bottom cut guarantees there is always one. -/
theorem planarGap_of_avoids (z : ℝ) (hz : ∀ e, planarCut F root e ≠ ↑z) :
    ∃ t, PlanarGap F root t z := by
  let s := {e | planarCut F root e < ↑z}
  have hs : s.Nonempty := ⟨root, by simp [s]⟩
  obtain ⟨p, hp, hm⟩ := Set.exists_max_image s (planarCut F root) (Set.toFinite _) hs
  refine ⟨⟨_, p, rfl⟩, ?_⟩
  intro e
  change if planarCut F root e ≤ planarCut F root p then _ else _
  split_ifs with h
  · exact lt_of_le_of_lt h hp
  · exact lt_of_le_of_ne (le_of_not_gt (fun he => h (hm e he))) (hz e).symm

/-- A real coordinate exists in every gap, including the gap following
the last cut and the gap preceding all finite cuts. -/
theorem planarGap_nonempty (t : PlanarLine F root) : ∃ z, PlanarGap F root t z := by
  let s := {e | t.val < planarCut F root e}
  obtain ⟨u, hu, hu'⟩ : ∃ u : WithBot ℝ, t.val < u ∧ ∀ e ∈ s, u < planarCut F root e := by
    rcases s.eq_empty_or_nonempty with h | h
    · obtain ⟨u, hu⟩ := exists_gt t.val
      exact ⟨u, hu, by simp [h]⟩
    · obtain ⟨p, hp, hm⟩ := Set.exists_min_image s (planarCut F root) (Set.toFinite _) h
      obtain ⟨u, hu, hup⟩ := exists_between (show t.val < planarCut F root p from hp)
      exact ⟨u, hu, fun e he => hup.trans_le (hm e he)⟩
  induction u with
  | bot => exact False.elim (not_lt_bot hu)
  | coe z =>
    refine ⟨z, fun e => ?_⟩
    split_ifs with h
    · exact lt_of_le_of_lt h hu
    · exact hu' e (lt_of_not_ge h)

end

end PlanarMenus.Architecture.Readout
