module

public import PlanarMenus.Architecture.Readout.PlanarSectorRealization
import Mathlib.Tactic

/-! # Oriented turns and ternary winners

For a counterclockwise turn of less than a half-turn, the probability
of winning against both adjacent vertices is the arc mass between the
outward normals to the incoming and outgoing edges.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

variable {I α : Type*}

/-- A start lies in the preceding winning semicircle. The part of that
semicircle left after imposing the reverse comparison ends at the start. -/
theorem rayHalf_inter_opposite [LinearOrder α] {r s : Bool ×ₗ α}
    (h : s ∈ rayHalf r) :
    rayHalf r ∩ rayHalf (oppositeRay s) = sectorArc r s := by
  obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective r
  obtain ⟨⟨c, u⟩, rfl⟩ := toLex.surjective s
  rw [mem_rayHalf] at h
  by_cases hbc : c = b
  · subst c
    rw [ite_eq_left rfl] at h
    rcases h.eq_or_lt with rfl | hlt
    · simp [rayHalf_oppositeRay, sectorArc]
    · simpa only [oppositeRay, ofLex_toLex, Bool.not_not] using rayHalf_inter_different b hlt
  · rw [ite_eq_right hbc] at h
    have hcb : c = (!b) := by cases b <;> cases c <;> simp_all
    subst c
    simpa only [oppositeRay, ofLex_toLex, Bool.not_not] using rayHalf_inter_same b h.le

private theorem cut_before_of_det {c d u v : ℝ} (h : 0 < c*v - d*u) :
    let b := decide (if d = 0 then c < 0 else d < 0)
    let a := decide (if v = 0 then u < 0 else v < 0)
    let t : WithBot ℝ := if d = 0 then ⊥ else ↑(-c/d)
    let s : WithBot ℝ := if v = 0 then ⊥ else ↑(-u/v)
    if a = b then t ≤ s else s < t := by
  dsimp only
  by_cases hd : d = 0
  · rw [hd, zero_mul, sub_zero] at h
    rcases mul_pos_iff.mp h with ⟨hc, hv⟩ | ⟨hc, hv⟩
    · simp [hd, hv.ne', hv.not_gt, hc.not_gt]
    · simp [hd, hv.ne, hv, hc]
  by_cases hv : v = 0
  · rw [hv, mul_zero, zero_sub, neg_pos] at h
    rcases mul_neg_iff.mp h with ⟨hd', hu⟩ | ⟨hd', hu⟩
    · simp [hv, hd, hd'.not_gt, hu]
    · simp [hv, hd, hd', hu.not_gt]
  rcases lt_or_gt_of_ne hd with hn | hp <;> rcases lt_or_gt_of_ne hv with vn | vp
  · have hlt : -c/d < -u/v := by
      rw [div_lt_iff_of_neg hn, div_mul_eq_mul_div, div_lt_iff_of_neg vn]
      linarith only [h]
    simp [hd, hv, hn, vn, hlt.le]
  · have hlt : -u/v < -c/d := by
      rw [div_lt_iff₀ vp, div_mul_eq_mul_div, lt_div_iff_of_neg hn]
      linarith only [h]
    simp [hd, hv, hn, vp.not_gt, hlt]
  · have hlt : -u/v < -c/d := by
      rw [div_lt_iff_of_neg vn, div_mul_eq_mul_div, div_lt_iff₀ hp]
      linarith only [h]
    simp [hd, hv, hp.not_gt, vn, hlt]
  · have hlt : -c/d < -u/v := by
      rw [div_lt_div_iff₀ hp vp]
      linarith only [h]
    simp [hd, hv, hp.not_gt, vp.not_gt, hlt.le]

variable {F : I → ℝ × ℝ} (root : RankingPair I)

/-- A positive signed turn between two chords puts the second normal
inside the semicircle starting at the first normal. -/
theorem planarRay_mem_of_pos (hf : Function.Injective F) {e f : RankingPair I}
    (h : 0 < planarSlope F e f) :
    planarRay F root f ∈ rayHalf (planarRay F root e) := by
  have hdet : 0 < planarOffset F root e * planarSlope F root f -
      planarSlope F root e * planarOffset F root f := by
    convert mul_pos (planarOffset_self_pos F root hf) h using 1
    unfold planarOffset planarSlope
    ring
  unfold planarRay
  rw [mem_rayHalf]
  exact cut_before_of_det hdet

/-- The ray pair bounding an exposed winner at a left turn. -/
theorem planarSectorWins_turn (hf : Function.Injective F) {i j k : I}
    (hj : i ≠ j) (hk : k ≠ i)
    (h : 0 < planarSlope F ⟨(i, j), hj⟩ ⟨(k, i), hk⟩) :
    planarSectorWins F root {i, j, k} i =
      sectorArc (planarRay F root ⟨(i, j), hj⟩) (planarRay F root ⟨(k, i), hk⟩) := by
  rw [planarSectorWins_triple F root hj.symm hk,
    ← rayHalf_inter_opposite (planarRay_mem_of_pos root hf h),
    ← planarRay_reverse F root hf]

end PlanarMenus.Architecture.Readout
