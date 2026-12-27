module

public import PlanarMenus.Architecture.Readout.PlanarSmallGraph
public import PlanarMenus.Architecture.Readout.PlanarConvexMenu
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic

/-! # Diameter for the small-menu graph on a convex polygon

A backward hull edge can appear only in its own binary menu.
Thus disjoint sides give leaves whose neighbours are nonadjacent.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset SimpleGraph
open scoped Fin.CommRing

variable {α : Type*} [LinearOrder α] {n : ℕ} [NeZero n]

theorem sectorArc_endpoints_eq {a b c d : α} (hne : a ≠ b)
    (he : sectorArc a b = sectorArc c d) : a = c ∧ b = d := by
  have ha := Set.ext_iff.mp he a
  have hb := Set.ext_iff.mp he b
  have hc := Set.ext_iff.mp he c
  have hd := Set.ext_iff.mp he d
  clear he
  unfold sectorArc at ha hb hc hd
  split_ifs at ha hb hc hd <;> simp only [Set.mem_Ico, Set.mem_union, Set.mem_Ici,
    Set.mem_Iio] at ha hb hc hd <;> grind

private theorem directed_edge_gap {F : Fin n → ℝ × ℝ} (root : RankingPair (Fin n))
    (hf : Function.Injective F) (hp : NoParallelChords F) (hc : CyclicConvexPoints F)
    {e f : GapRay n} (hne : e ≠ f) (b : PlanarSmallIndex F root)
    (he : b.val.1 = gapRayLabel root hf hp e) (hF : b.val.2 = gapRayLabel root hf hp f) :
    e.finish = f.start ∧ e.gap + f.gap ≤ n := by
  obtain ⟨M, i, hM, hi, hreport⟩ := b.property
  obtain ⟨z, hz⟩ := exists_gapArc_of_mem (by omega : 2 ≤ M.card) hi
  have harc := gapRayLabel_arc root hf hp hc M z
  rw [hz, hreport, he, hF] at harc
  obtain ⟨h₁, h₂⟩ := sectorArc_endpoints_eq ((gapRayLabel root hf hp).injective.ne hne) harc
  have h₁' := (gapRayLabel root hf hp).injective h₁
  have h₂' := (gapRayLabel root hf hp).injective h₂
  have hz' := z.property
  rw [← h₁', ← h₂'] at hz'
  refine ⟨hz'.2.2, ?_⟩
  calc
    _ = ∑ r ∈ ({e, f} : Finset (GapRay n)), r.gap := by rw [sum_pair hne]
    _ ≤ ∑ r ∈ gapRays M, r.gap := by
      apply sum_le_sum_of_subset
      intro r hr
      rw [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hz'.1
      · exact hz'.2.1
    _ ≤ n := forward_gaps_le M

/-- Adjacent directed segments in the menu graph share a vertex and
cannot together traverse more than one circuit of the polygon. -/
theorem planarSmall_adj_gap {F : Fin n → ℝ × ℝ} (root : RankingPair (Fin n))
    (hf : Function.Injective F) (hp : NoParallelChords F) (hc : CyclicConvexPoints F)
    {e f : GapRay n} (h : (planarSmallGraph F root).Adj
      (gapRayLabel root hf hp e) (gapRayLabel root hf hp f)) :
    (e.finish = f.start ∨ f.finish = e.start) ∧ e.gap + f.gap ≤ n := by
  have hne : e ≠ f := fun he => h.ne (congrArg _ he)
  rcases h.2 with ⟨b, he, hF⟩ | ⟨b, hF, he⟩
  · have hb := directed_edge_gap root hf hp hc hne b he hF
    exact ⟨Or.inl hb.1, hb.2⟩
  · have hb := directed_edge_gap root hf hp hc hne.symm b hF he
    exact ⟨Or.inr hb.1, by rw [Nat.add_comm]; exact hb.2⟩

/-- The directed side from a vertex to its successor. -/
def GapRay.forwardSide (hn : 2 ≤ n) (i : Fin n) : GapRay n :=
  GapRay.ofGap i 1 (by decide) hn

/-- The directed side from a vertex's successor back to the vertex. -/
def GapRay.backwardSide (hn : 2 ≤ n) (i : Fin n) : GapRay n :=
  GapRay.ofGap (i + 1) (n - 1) (by omega) (by omega)

variable {F : Fin n → ℝ × ℝ} (root : RankingPair (Fin n))
  (hf : Function.Injective F) (hp : NoParallelChords F) (hc : CyclicConvexPoints F)

open GapRay

private theorem forward_finish (hn : 2 ≤ n) (i : Fin n) :
    (forwardSide hn i).finish = i + 1 := by
  simp [forwardSide, finish]

private theorem backward_finish (hn : 2 ≤ n) (i : Fin n) :
    (backwardSide hn i).finish = i := by
  rw [backwardSide, finish, start_ofGap, gap_ofGap,
    Nat.cast_sub (by omega : 1 ≤ n), Fin.natCast_self, Nat.cast_one]
  abel

include hc in
theorem planarSmall_side_leaf (hn : 2 ≤ n) (i : Fin n) {x}
    (h : (planarSmallGraph F root).Adj (gapRayLabel root hf hp (backwardSide hn i)) x) :
    x = gapRayLabel root hf hp (forwardSide hn i) := by
  obtain ⟨e, rfl⟩ := (gapRayLabel root hf hp).surjective x
  obtain ⟨hinc, hg⟩ := planarSmall_adj_gap root hf hp hc h
  have hgap : e.gap = 1 := by
    rw [backwardSide, gap_ofGap] at hg
    have := e.gap_pos
    omega
  apply congrArg (gapRayLabel root hf hp)
  apply GapRay.eq_of_start_gap
  · change e.start = i
    rcases hinc with ha | ha
    · rw [backward_finish] at ha
      exact ha.symm
    · change e.finish = i + 1 at ha
      rw [finish, hgap, Nat.cast_one] at ha
      exact add_right_cancel ha
  · simpa [forwardSide] using hgap

include hc in
/-- The two inward normals to disjoint hull sides are four steps
apart. Reversing the first side reduces the distance to three. -/
theorem planarSmall_disjoint_sides (hn : 2 ≤ n) {i j : Fin n}
    (hij : i ≠ j) (hi : i + 1 ≠ j) (hj : j + 1 ≠ i) :
    let L := gapRayLabel root hf hp
    let G := planarSmallGraph F root
    G.dist (L (forwardSide hn i)) (L (backwardSide hn j)) = 3 ∧
    G.dist (L (backwardSide hn i)) (L (backwardSide hn j)) = 4 := by
  let L := gapRayLabel root hf hp
  let G := planarSmallGraph F root
  let a := forwardSide hn i
  let b := forwardSide hn j
  let c := backwardSide hn i
  let d := backwardSide hn j
  have conn : G.Connected := planarSmall_connected root hf
  have hab : L a ≠ L b := L.injective.ne fun h => hij (congrArg GapRay.start h)
  have had : L a ≠ L d := L.injective.ne fun h => hj (congrArg GapRay.start h.symm)
  have hcd : L c ≠ L d := L.injective.ne fun h =>
    hij (add_right_cancel (show i + 1 = j + 1 from congrArg GapRay.start h))
  have hsep : ¬ G.Adj (L a) (L b) := by
    intro h
    rcases (planarSmall_adj_gap root hf hp hc h).1 with h' | h'
    · exact hi ((forward_finish hn i).symm.trans h')
    · exact hj ((forward_finish hn j).symm.trans h')
  have first_step {u v w} (hne : u ≠ w) (hu : ∀ z, G.Adj u z → z = v) :
      G.dist v w + 1 ≤ G.dist u w := by
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist u w
    rw [← hp]
    cases p with
    | nil => exact (hne rfl).elim
    | cons h p =>
      rw [Walk.length_cons, ← hu _ h]
      exact Nat.add_le_add_right (SimpleGraph.dist_le p) _
  have h₂ := conn.one_lt_dist_of_ne_of_not_adj hab hsep
  have h₃ : G.dist (L b) (L a) + 1 ≤ G.dist (L d) (L a) :=
    first_step had.symm fun _ => planarSmall_side_leaf root hf hp hc hn j
  rw [SimpleGraph.dist_comm (u := L b), SimpleGraph.dist_comm (u := L d)] at h₃
  have h₄ : G.dist (L a) (L d) + 1 ≤ G.dist (L c) (L d) :=
    first_step hcd fun _ => planarSmall_side_leaf root hf hp hc hn i
  have ht : G.dist (L c) (L d) ≤ 4 := by
    exact_mod_cast natCast_dist_le_edist.trans (planarSmall_global hf (L c) (L d))
  change G.dist (L a) (L d) = 3 ∧ G.dist (L c) (L d) = 4
  omega

include hf hp hc in
/-- Every strictly convex configuration without parallel chords and
with at least four alternatives attains the universal bound. -/
theorem planarSmall_convex_diameter (hn : 4 ≤ n) : (planarSmallGraph F root).ediam = 4 := by
  refine le_antisymm (ediam_le_of_edist_le (planarSmall_global hf)) ?_
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨2, by omega⟩
  have hi : (i + 1).val = 1 := Fin.val_add_one_of_lt' (i := i) (by change 0 + 1 < n; omega)
  have hj : (j + 1).val = 3 := Fin.val_add_one_of_lt' (i := j) (by change 2 + 1 < n; omega)
  have hij : i ≠ j := fun h => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val h)
  have hi' : i + 1 ≠ j := fun h =>
    (by decide : (1 : ℕ) ≠ 2) (hi.symm.trans (congrArg Fin.val h))
  have hj' : j + 1 ≠ i := fun h =>
    (by decide : (3 : ℕ) ≠ 0) (hj.symm.trans (congrArg Fin.val h))
  have ht := (planarSmall_disjoint_sides root hf hp hc (by omega) hij hi' hj').2
  have b := (Nat.cast_le (α := ENat)).mpr ht.ge
  exact_mod_cast b.trans (natCast_dist_le_edist.trans edist_le_ediam)

end PlanarMenus.Architecture.Readout
