module

public import PlanarMenus.Architecture.Readout.PlanarAnchorStatement
public import PlanarMenus.Architecture.Readout.PlanarTurn
import Mathlib.Tactic

/-! # A minimum scalar design with a prescribed alternative

Each line receives one binary comparison. A line incident to the anchor
attaches to the reference line. Every other line attaches to an incident
line. These attachments cost one ternary winner probability each.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open SimpleGraph

noncomputable section

variable {I : Type*} (F : I → ℝ × ℝ) (root : RankingPair I)

/-- The line underlying the oriented normal to a particular chord. -/
def pairLine (e : RankingPair I) : PlanarLine F root := ⟨_, e, rfl⟩

theorem pairLine_reverse (hf : Function.Injective F) (e : RankingPair I) :
    pairLine F root ⟨(e.1.2, e.1.1), e.2.symm⟩ = pairLine F root e :=
  congrArg (fun x => (ofLex x).2) (planarRay_reverse F root hf e)

/-- A projective line arising from a comparison against the anchor. -/
def AnchorLine (L : PlanarLine F root) : Prop :=
  ∃ j, ∃ h : root.1.1 ≠ j, L = pairLine F root ⟨(root.1.1, j), h⟩

private def JoinsLines (L M : PlanarLine F root) (x y : PlanarSector F root) : Prop :=
  ((ofLex x).2 = L ∧ (ofLex y).2 = M) ∨ ((ofLex x).2 = M ∧ (ofLex y).2 = L)

private theorem anchor_triple (hf : Function.Injective F) {i j k : I}
    (hj : i ≠ j) (hk : i ≠ k) (ha : root.1.1 ∈ ({i, j, k} : Set I))
    (hne : pairLine F root ⟨(i, j), hj⟩ ≠ pairLine F root ⟨(i, k), hk⟩) :
    ∃ x y, AnchoredWinnerArc F root x y ∧
      JoinsLines F root (pairLine F root ⟨(i, j), hj⟩) (pairLine F root ⟨(i, k), hk⟩) x y := by
  have hjk : j ≠ k := by
    rintro rfl
    exact hne rfl
  have hn : planarSlope F ⟨(i, j), hj⟩ ⟨(k, i), hk.symm⟩ ≠ 0 := by
    intro ht
    apply hne
    rw [← pairLine_reverse F root hf ⟨(i, k), hk⟩]
    exact Subtype.ext ((planarCut_eq_iff F root hf _ _).mpr ht)
  rcases lt_or_gt_of_ne hn with h | h
  · have ht : 0 < planarSlope F ⟨(i, k), hk⟩ ⟨(j, i), hj.symm⟩ := by
      convert neg_pos.mpr h using 1
      dsimp [planarSlope, rankingDelta]
      ring
    refine ⟨_, _, ⟨i, k, j, hk, hj, hjk.symm, ?_,
      planarSectorWins_turn root hf hk hj.symm ht⟩, Or.inr ⟨rfl, ?_⟩⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      tauto
    · exact pairLine_reverse F root hf ⟨(i, j), hj⟩
  · exact ⟨_, _, ⟨i, j, k, hj, hk, hjk, ha, planarSectorWins_turn root hf hj hk.symm h⟩,
      Or.inl ⟨rfl, pairLine_reverse F root hf ⟨(i, k), hk⟩⟩⟩

private theorem anchor_attachment (hf : Function.Injective F)
    (L : PlanarLine F root) (hL : L ≠ basePlanarLine F root) :
    ∃ M x y, AnchorLine F root M ∧ (AnchorLine F root L → M = basePlanarLine F root) ∧
      AnchoredWinnerArc F root x y ∧ JoinsLines F root L M x y := by
  by_cases ha : AnchorLine F root L
  · obtain ⟨j, hj, rfl⟩ := ha
    obtain ⟨x, y, hxy⟩ := anchor_triple F root hf hj root.2 (by simp) hL
    exact ⟨basePlanarLine F root, x, y, ⟨_, root.2, rfl⟩, fun _ => rfl, hxy⟩
  · obtain ⟨_, ⟨⟨i, j⟩, hj⟩, rfl⟩ := L
    change ¬ AnchorLine F root (pairLine F root ⟨(i, j), hj⟩) at ha
    have hi : i ≠ root.1.1 := by
      intro h
      subst i
      exact ha ⟨j, hj, rfl⟩
    have hi' : AnchorLine F root (pairLine F root ⟨(i, root.1.1), hi⟩) :=
      ⟨i, hi.symm, pairLine_reverse F root hf ⟨(root.1.1, i), hi.symm⟩⟩
    obtain ⟨x, y, hxy⟩ := anchor_triple F root hf hj hi (by simp)
      (fun h => ha (h.symm ▸ hi'))
    exact ⟨_, x, y, hi', fun h => False.elim (ha h), hxy⟩

private theorem binary_line (hf : Function.Injective F) (L : PlanarLine F root) :
    ∃ i j, i ≠ j ∧ planarSectorWins F root {i, j} i =
      sectorArc (toLex (false, L)) (toLex (true, L)) := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, he⟩ := planarRay_surjective F root hf (toLex (false, L))
  change i ≠ j at hij
  change planarRay F root ⟨(i, j), hij⟩ = _ at he
  refine ⟨i, j, hij, ?_⟩
  have ht := planarSectorWins_triple F root hij.symm hij.symm
  simp only [Set.insert_eq_of_mem (Set.mem_singleton j), Set.inter_self, he] at ht
  exact ht

variable [Fintype I] [DecidableEq I]

/-- At most two ternary links suffice to reach the reference line from
any other comparison line. Each link may require one binary reversal. -/
theorem planarAnchorAccuracy (hf : Function.Injective F) : PlanarAnchorAccuracy F root := by
  classical
  constructor
  · have h := Fintype.card_pos_iff.mpr (show Nonempty (PlanarLine F root) from
      ⟨basePlanarLine F root⟩)
    rw [card_planarSector]
    unfold PlanarAnchorIndex
    rw [Fintype.card_sum]
    simp only [Ne, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  let J := {L : PlanarLine F root // L ≠ basePlanarLine F root}
  choose M x y hm using fun L : J => anchor_attachment F root hf L L.property
  let u (L : PlanarLine F root) := toLex (false, L)
  let v (L : PlanarLine F root) := toLex (true, L)
  let a : PlanarAnchorIndex F root → PlanarSector F root := Sum.elim u x
  let b : PlanarAnchorIndex F root → PlanarSector F root := Sum.elim v y
  refine ⟨a, b, binary_line F root hf, fun L => (hm L).2.2.1, ?_⟩
  let G := sectorGraph a b
  have vertical (r : PlanarSector F root) : G.Reachable (u (ofLex r).2) r := by
    obtain ⟨⟨s, t⟩, rfl⟩ := toLex.surjective r
    cases s
    · exact Reachable.rfl
    · exact sectorGraph_reachable a b (.inl t)
  have step (L : J) : G.Reachable (u L) (u (M L)) := by
    have edge : G.Reachable (x L) (y L) := sectorGraph_reachable a b (.inr L)
    have link := ((vertical (x L)).trans edge).trans (vertical (y L)).symm
    rcases (hm L).2.2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy] at link
      exact link
    · rw [hx, hy] at link
      exact link.symm
  have direct (L : PlanarLine F root) (hL : AnchorLine F root L) :
      G.Reachable (u (basePlanarLine F root)) (u L) := by
    by_cases he : L = basePlanarLine F root
    · rw [he]
    · have h := step ⟨L, he⟩
      rw [(hm ⟨L, he⟩).2.1 hL] at h
      exact h.symm
  have hc : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨u (basePlanarLine F root), fun r => Reachable.trans ?_ (vertical r)⟩
    by_cases h : (ofLex r).2 = basePlanarLine F root
    · rw [h]
    let L : J := ⟨(ofLex r).2, h⟩
    exact (direct (M L) (hm L).1).trans (step L).symm
  refine ⟨hc, ?_⟩
  have short (j : PlanarAnchorIndex F root) : G.dist (a j) (b j) ≤ 1 := by
    by_cases he : a j = b j
    · simp [he]
    exact ((dist_eq_one_iff_adj (G := G)).mpr ⟨he, Or.inl ⟨j, rfl, rfl⟩⟩).le
  have same (r s : PlanarSector F root) (he : (ofLex r).2 = (ofLex s).2) :
      G.dist r s ≤ 1 := by
    obtain ⟨⟨p, L⟩, rfl⟩ := toLex.surjective r
    obtain ⟨⟨q, K⟩, rfl⟩ := toLex.surjective s
    change L = K at he
    subst K
    cases p <;> cases q
    · simp
    · exact short (.inl L)
    · rw [dist_comm]
      exact short (.inl L)
    · simp
  have climb (r : PlanarSector F root) (hr : (ofLex r).2 ≠ basePlanarLine F root) :
      ∃ s, G.dist r s ≤ 2 ∧ (ofLex s).2 = M ⟨(ofLex r).2, hr⟩ := by
    let L : J := ⟨(ofLex r).2, hr⟩
    have he : G.dist (x L) (y L) ≤ 1 := short (.inr L)
    rcases (hm L).2.2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨y L, (hc.dist_triangle (v := x L)).trans
        (Nat.add_le_add (same r (x L) hx.symm) he), hy⟩
    · rw [dist_comm] at he
      exact ⟨x L, (hc.dist_triangle (v := y L)).trans
        (Nat.add_le_add (same r (y L) hy.symm) he), hx⟩
  have near (r : PlanarSector F root) (hr : AnchorLine F root (ofLex r).2) :
      ∃ s, G.dist r s ≤ 2 ∧ (ofLex s).2 = basePlanarLine F root := by
    by_cases he : (ofLex r).2 = basePlanarLine F root
    · exact ⟨r, by simp, he⟩
    obtain ⟨s, hs, h⟩ := climb r he
    exact ⟨s, hs, h.trans ((hm _).2.1 hr)⟩
  have route (r : PlanarSector F root) :
      ∃ s, G.dist r s ≤ 4 ∧ (ofLex s).2 = basePlanarLine F root := by
    by_cases he : (ofLex r).2 = basePlanarLine F root
    · exact ⟨r, by simp, he⟩
    obtain ⟨p, hp, he'⟩ := climb r he
    obtain ⟨s, hs, h⟩ := near p (by rw [he']; exact (hm _).1)
    exact ⟨s, (hc.dist_triangle (v := p)).trans (Nat.add_le_add hp hs), h⟩
  intro r s
  obtain ⟨p, hp, ep⟩ := route r
  obtain ⟨q, hq, eq⟩ := route s
  rw [dist_comm] at hq
  exact (hc.dist_triangle (v := p)).trans (Nat.add_le_add hp
    ((hc.dist_triangle (v := q)).trans (Nat.add_le_add (same p q (ep.trans eq.symm)) hq)))

/-- The prescribed anchor design selects m binary and m−1 ternary
winner probabilities and identifies every distribution of rankings. -/
theorem planarAnchorDesign (hf : Function.Injective F) : PlanarAnchorDesign F root := by
  obtain ⟨hc, a, b, h1, h2, hg, _⟩ := planarAnchorAccuracy F root hf
  exact ⟨hc, a, b, h1, h2, arcsIdentify_of_connected hg⟩

end

end PlanarMenus.Architecture.Readout
