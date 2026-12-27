module

public import PlanarMenus.Architecture.Readout.PlanarCutGeometry
public import PlanarMenus.Architecture.Readout.PlanarWinnerArcs
import Mathlib.Tactic

/-! # The realizable ranking laws are exactly the sector laws

The homogeneous planar score admits a projective coordinate on each open
half-turn. Realizing the sector after a boundary uses a value strictly
inside the next gap. No perturbation or general position condition on the
point configuration is needed.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

noncomputable section

variable {α I : Type*}

/-- A sector is determined by membership in the set of all semicircles. -/
theorem rayHalf_separates [LinearOrder α] {x y : Bool ×ₗ α}
    (h : ∀ r, x ∈ rayHalf r ↔ y ∈ rayHalf r) : x = y := by
  obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨c, u⟩, rfl⟩ := toLex.surjective y
  have hy := (h (toLex (b, t))).mp (by simp [mem_rayHalf])
  have hx := (h (toLex (c, u))).mpr (by simp [mem_rayHalf])
  rw [mem_rayHalf] at hx hy
  by_cases hb : b = c
  · subst c
    rw [ite_eq_left rfl] at hx hy
    rw [le_antisymm hx hy]
  · rw [ite_eq_right hb] at hx
    rw [ite_eq_right (Ne.symm hb)] at hy
    exact False.elim (lt_asymm hx hy)

private theorem affine_cut_signs (c d z : ℝ) (t : WithBot ℝ) (hc : d = 0 → c ≠ 0)
    (hg : let a : WithBot ℝ := if d = 0 then ⊥ else ↑(-c/d)
          if a ≤ t then a < ↑z else ↑z < a) :
    let a : WithBot ℝ := if d = 0 then ⊥ else ↑(-c/d)
    let b := decide (if d = 0 then c < 0 else d < 0)
    ((if false = b then a ≤ t else t < a) ↔ 0 < c + d*z) ∧
      ((if true = b then a ≤ t else t < a) ↔ c + d*z < 0) := by
  dsimp only at hg ⊢
  by_cases hd : d = 0
  · rcases lt_or_gt_of_ne (hc hd) with h | h <;> simp [hd, h, h.not_gt]
  simp only [ite_eq_right hd] at hg ⊢
  rcases lt_or_gt_of_ne hd with h | h
  · split_ifs at hg with ht
    · have hneg : c + d*z < 0 := by
        linarith only [(div_lt_iff_of_neg h).mp (WithBot.coe_lt_coe.mp hg)]
      simp [h, ht, ht.not_gt, hneg, hneg.not_gt]
    · have hpos : 0 < c + d*z := by
        linarith only [(lt_div_iff_of_neg h).mp (WithBot.coe_lt_coe.mp hg)]
      simp [h, ht, lt_of_not_ge ht, hpos, hpos.not_gt]
  · split_ifs at hg with ht
    · have hpos : 0 < c + d*z := by
        linarith only [(div_lt_iff₀ h).mp (WithBot.coe_lt_coe.mp hg)]
      simp [h.not_gt, ht, ht.not_gt, hpos, hpos.not_gt]
    · have hneg : c + d*z < 0 := by
        linarith only [(lt_div_iff₀ h).mp (WithBot.coe_lt_coe.mp hg)]
      simp [h.not_gt, ht, lt_of_not_ge ht, hneg, hneg.not_gt]

variable (F : I → ℝ × ℝ) (root : RankingPair I)

/-- The affine sign description on the two successive half-turns. -/
theorem planarGap_affine (hf : Function.Injective F) {t : PlanarLine F root} {z : ℝ}
    (hg : PlanarGap F root t z) (e : RankingPair I) :
    (toLex (false, t) ∈ rayHalf (planarRay F root e) ↔
      0 < planarOffset F root e + planarSlope F root e * z) ∧
    (toLex (true, t) ∈ rayHalf (planarRay F root e) ↔
      planarOffset F root e + planarSlope F root e * z < 0) := by
  unfold planarRay
  rw [mem_rayHalf, mem_rayHalf]
  exact affine_cut_signs _ _ _ _ (planarOffset_ne_zero F root hf) (hg e)

/-- Comparison scores at a chart value and an oriented scaling factor. -/
theorem planarScore_chart (w : ℝ × ℝ) (s z : ℝ)
    (h : ∀ e, planarScore F w e.1.1 - planarScore F w e.1.2 =
      s * (planarOffset F root e + planarSlope F root e * z))
    (hf : Function.Injective F) (hs : s ≠ 0) {t : PlanarLine F root}
    (hg : PlanarGap F root t z) :
    Function.Injective (planarScore F w) ∧
      PlanarRepresents F root (toLex (decide (s < 0), t)) w := by
  constructor
  · intro i j hij
    by_contra hne
    let e : RankingPair I := ⟨(i, j), hne⟩
    have hn : planarOffset F root e + planarSlope F root e * z = 0 :=
      (mul_eq_zero.mp ((h e).symm.trans (sub_eq_zero.mpr hij))).resolve_left hs
    have hn' := hg e
    by_cases hd : planarSlope F root e = 0
    · rw [hd, zero_mul, add_zero] at hn
      exact planarOffset_ne_zero F root hf hd hn
    · have hz : planarCut F root e = ↑z := by
        unfold planarCut
        rw [ite_eq_right hd, WithBot.coe_inj, div_eq_iff hd]
        linarith only [hn]
      rw [hz] at hn'
      split at hn' <;> exact lt_irrefl _ hn'
  · intro e
    change planarScore F w e.1.2 < planarScore F w e.1.1 ↔ _
    rw [← sub_pos, h]
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · simp only [mul_pos_iff, hneg, hneg.not_gt, false_and, true_and, false_or]
      exact (planarGap_affine F root hf hg e).2.symm
    · rw [decide_eq_false hpos.not_gt, mul_pos_iff_of_pos_left hpos]
      exact (planarGap_affine F root hf hg e).1.symm

variable [Finite I]

/-- Every sector gives an actual strict order of the original scores. -/
theorem planarSector_realized (hf : Function.Injective F) (x : PlanarSector F root) :
    ∃ w, Function.Injective (planarScore F w) ∧ PlanarRepresents F root x w := by
  obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective x
  obtain ⟨z, hz⟩ := planarGap_nonempty F root t
  let s : ℝ := if b then -1 else 1
  have hs : s ≠ 0 := by cases b <;> norm_num [s]
  have hb : decide (s < 0) = b := by cases b <;> norm_num [s]
  let a := (rankingDelta F root).1
  let c := (rankingDelta F root).2
  let w := (s*(a - c*z), s*(c + a*z))
  refine ⟨w, ?_⟩
  rw [← hb]
  apply planarScore_chart F root w s z _ hf hs hz
  intro e
  dsimp [planarScore, w, a, c, planarOffset, planarSlope, rankingDelta]
  ring

/-- Every strict score direction is represented by one of the sectors. -/
theorem planarSector_of_strict (hf : Function.Injective F) (w : ℝ × ℝ)
    (hw : Function.Injective (planarScore F w)) :
    ∃ x, PlanarRepresents F root x w := by
  let a := (rankingDelta F root).1
  let b := (rankingDelta F root).2
  have hn : a*a + b*b ≠ 0 := (planarOffset_self_pos F root hf).ne'
  have hw' : a*w.1 + b*w.2 ≠ 0 := by
    rw [show a*w.1 + b*w.2 = planarScore F w root.1.1 - planarScore F w root.1.2 by
      dsimp [planarScore, a, b, rankingDelta]
      ring]
    exact sub_ne_zero.mpr (hw.ne root.2)
  let z := (a*w.2 - b*w.1) / (a*w.1 + b*w.2)
  let s := (a*w.1 + b*w.2) / (a*a + b*b)
  have hs : s ≠ 0 := div_ne_zero hw' hn
  have hchart (e : RankingPair I) :
      planarScore F w e.1.1 - planarScore F w e.1.2 =
        s * (planarOffset F root e + planarSlope F root e * z) := by
    change _ = s * (a * (rankingDelta F e).1 + b * (rankingDelta F e).2 +
      (a * (rankingDelta F e).2 - b * (rankingDelta F e).1) * z)
    dsimp only [s, z]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    field_simp
    dsimp [planarScore, rankingDelta]
    ring
  have havoid (e : RankingPair I) : planarCut F root e ≠ ↑z := by
    intro he
    unfold planarCut at he
    split_ifs at he with hd
    · exact WithBot.coe_ne_bot he.symm
    rw [WithBot.coe_inj, div_eq_iff hd] at he
    have hzero : planarOffset F root e + planarSlope F root e * z = 0 := by
      linarith only [he]
    have h := hchart e
    rw [hzero, mul_zero, sub_eq_zero] at h
    exact e.2 (hw h)
  obtain ⟨t, ht⟩ := planarGap_of_avoids F root z havoid
  exact ⟨_, (planarScore_chart F root w s z hchart hf hs ht).2⟩

/-- Projective cuts classify the comparison lines and their two oriented
copies parameterize precisely the realizable complete ranking patterns. -/
theorem planarSectorRealization (hf : Function.Injective F) :
    PlanarSectorRealization F root := by
  refine ⟨planarCut_eq_iff F root hf, ?_, planarSector_realized F root hf⟩
  intro w hw
  obtain ⟨x, hx⟩ := planarSector_of_strict F root hf w hw
  refine ⟨x, hx, ?_⟩
  intro y hy
  apply rayHalf_separates
  intro r
  obtain ⟨e, rfl⟩ := planarRay_surjective F root hf r
  exact (hy e).symm.trans (hx e)

omit [Finite I] in
/-- The size of the finite complete-ranking support is twice the number
of distinct comparison lines. -/
theorem card_planarSector [Fintype I] [DecidableEq I] :
    Fintype.card (PlanarSector F root) = 2 * Fintype.card (PlanarLine F root) := by
  simp only [PlanarSector, Fintype.card_lex, Fintype.card_prod, Fintype.card_bool]

end

end PlanarMenus.Architecture.Readout
