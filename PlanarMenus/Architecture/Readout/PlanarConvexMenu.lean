module

public import PlanarMenus.Architecture.Readout.PlanarConvexMenuStatement
public import PlanarMenus.Architecture.Readout.PlanarWholeMenuLower
public import PlanarMenus.Architecture.Readout.PlanarTurn
import Mathlib.Tactic

/-! # Directed chord labels for convex planar readouts

Every selected polygon edge has the other selected points strictly to
its left. A score beats the entire menu at a vertex exactly when it beats
both neighbours. The signed area test then fixes both endpoints of its arc.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open scoped Fin.CommRing
open PlanarMenus.Foundations.Choice PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Sequence

noncomputable section

variable {I ι O : Type*} {n : ℕ}

theorem planarRay_injective {F : I → ℝ × ℝ} (root : RankingPair I)
    (hf : Function.Injective F) (hp : NoParallelChords F) :
    Function.Injective (planarRay F root) := by
  intro e f he
  have ht : planarCut F root e = planarCut F root f :=
    congrArg (fun r : PlanarSector F root => (ofLex r).2.val) he
  rcases hp e f ((planarCut_eq_iff F root hf _ _).mp ht) with h | h
  · exact h
  · have hrev : e = ⟨(f.1.2, f.1.1), f.2.symm⟩ := Subtype.ext h
    rw [hrev, planarRay_reverse F root hf] at he
    exact False.elim (Bool.not_ne_self _ (congrArg (fun r => (ofLex r).1) he))

/-- Only the two neighbours constrain a strict maximizer on a polygon.
The two neighbours may coincide when the menu is a pair. -/
theorem strictWinnerOn_planar_neighbours {F : I → ℝ × ℝ} {M : Set I} {i j k : I}
    (hi : i ∈ M) (hj : j ∈ M) (hk : k ∈ M) (hij : i ≠ j) (hki : k ≠ i)
    (left : ∀ t ∈ M, t ≠ j → t ≠ i → 0 < planarTurn F j i t)
    (right : ∀ t ∈ M, t ≠ i → t ≠ k → 0 < planarTurn F i k t)
    (w : ℝ × ℝ) :
    StrictWinnerOn M (planarScore F w) i ↔
      StrictWinnerOn {i, j, k} (planarScore F w) i := by
  constructor
  · intro h
    refine ⟨by simp, fun t ht hne => h.2 t ?_ hne⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  · intro h
    have h₁ := h.2 j (by simp) hij.symm
    have h₂ := h.2 k (by simp) hki
    refine ⟨hi, fun t ht hti => ?_⟩
    by_cases htj : t = j
    · exact htj.symm ▸ h₁
    by_cases htk : t = k
    · exact htk.symm ▸ h₂
    have hn : 0 ≤ planarTurn F j i k := by
      by_cases hkj : k = j
      · simp [hkj, planarTurn]
      · exact (left k hk hkj hki).le
    have hp := add_pos
      (mul_pos (right t ht hti htk) (sub_pos.mpr h₁))
      (mul_pos (left t ht htj hti) (sub_pos.mpr h₂))
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ hn
    convert hp using 1
    unfold planarTurn planarScore
    ring

/-- For a counterclockwise turn, the labels are the starts of the
comparisons associated to the two directed edges. -/
theorem planar_polygon_arc [Finite I] {F : I → ℝ × ℝ} (root : RankingPair I)
    (hf : Function.Injective F) {M : Set I} {i j k : I}
    (hi : i ∈ M) (hj : j ∈ M) (hk : k ∈ M) (hij : i ≠ j) (hki : k ≠ i)
    (left : ∀ t ∈ M, t ≠ j → t ≠ i → 0 < planarTurn F j i t)
    (right : ∀ t ∈ M, t ≠ i → t ≠ k → 0 < planarTurn F i k t) :
    planarSectorWins F root M i =
      sectorArc (planarRay F root ⟨(i, j), hij⟩) (planarRay F root ⟨(k, i), hki⟩) := by
  have he : planarSectorWins F root M i = planarSectorWins F root {i, j, k} i := by
    ext x
    obtain ⟨w, _, hx⟩ := planarSector_realized F root hf x
    rw [hx.wins_iff, hx.wins_iff]
    exact strictWinnerOn_planar_neighbours hi hj hk hij hki left right w
  rw [he]
  by_cases hkj : k = j
  · subst k
    rw [planarSectorWins_triple F root hij.symm hij.symm, Set.inter_self]
    exact congrArg (sectorArc (planarRay F root ⟨(i, j), hij⟩))
      (planarRay_reverse F root hf ⟨(i, j), hij⟩).symm
  · apply planarSectorWins_turn root hf hij hki
    convert left k hk hkj hki using 1
    dsimp [planarTurn, planarSlope, rankingDelta]
    ring

variable [NeZero n]

/-- The ordered comparison corresponding to a directed chord. -/
def GapRay.comparison (e : GapRay n) : RankingPair (Fin n) :=
  ⟨(e.finish, e.start), e.finish_ne_start⟩

theorem gapRay_comparison_bijective :
    Function.Bijective (GapRay.comparison (n := n)) := by
  constructor
  · intro e f h
    have hs : e.start = f.start := congrArg (fun q => q.val.2) h
    have he : e.finish = f.finish := congrArg (fun q => q.val.1) h
    unfold GapRay.finish at he
    rw [hs] at he
    have hgap := congrArg Fin.val (add_left_cancel he)
    rw [Fin.val_cast_of_lt e.gap_lt, Fin.val_cast_of_lt f.gap_lt] at hgap
    exact GapRay.eq_of_start_gap hs hgap
  · rintro ⟨⟨i, j⟩, hij⟩
    have hpos : 0 < (i-j).val :=
      Nat.pos_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr hij))
    refine ⟨GapRay.ofGap j _ hpos (i-j).isLt, ?_⟩
    apply Subtype.ext
    simp [GapRay.comparison, GapRay.finish]

variable {F : Fin n → ℝ × ℝ} (root : RankingPair (Fin n))

/-- An outward polygon normal labels the start of the comparison
where its finish first beats its start. -/
def gapRayLabel (hf : Function.Injective F) (hp : NoParallelChords F) :
    GapRay n ≃ PlanarSector F root :=
  Equiv.ofBijective (fun e => planarRay F root e.comparison)
    ((show Function.Bijective (planarRay F root) from
      ⟨planarRay_injective root hf hp, planarRay_surjective F root hf⟩).comp
      gapRay_comparison_bijective)

/-- Every other selected vertex lies strictly to the left of a directed
edge of the selected polygon. -/
theorem CyclicConvexPoints.supporting {M : Finset (Fin n)}
    (hc : CyclicConvexPoints F) {e : GapRay n} (he : e ∈ gapRays M)
    {i : Fin n} (hi : i ∈ M) (hs : i ≠ e.start) (ht : i ≠ e.finish) :
    0 < planarTurn F e.start e.finish i := by
  apply hc
  · exact Nat.pos_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr
      (sub_ne_zero.mpr e.finish_ne_start))
  · have hpos : 0 < (i - e.start).val :=
      Nat.pos_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr hs))
    have hle := gap_le_of_mem he hpos (by simpa using hi)
    rw [GapRay.finish, add_sub_cancel_left, Fin.val_cast_of_lt e.gap_lt]
    apply lt_of_le_of_ne hle
    intro heq
    apply ht
    rw [GapRay.finish, heq, Fin.cast_val_eq_self, add_sub_cancel]

theorem gapRayLabel_arc (hf : Function.Injective F) (hp : NoParallelChords F)
    (hc : CyclicConvexPoints F) (M : Finset (Fin n)) (e : GapArc M) :
    planarSectorWins F root M e.val.1.finish =
      sectorArc (gapRayLabel root hf hp e.val.1) (gapRayLabel root hf hp e.val.2) := by
  obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := e
  change a.finish = b.start at hab
  change a ∈ gapRays M at ha
  change b ∈ gapRays M at hb
  have hki : b.finish ≠ a.finish := by rw [hab]; exact b.finish_ne_start
  have he : b.comparison = ⟨(b.finish, a.finish), hki⟩ := Subtype.ext (Prod.ext rfl hab.symm)
  change planarSectorWins F root M a.finish =
    sectorArc (planarRay F root a.comparison) (planarRay F root b.comparison)
  rw [he]
  apply planar_polygon_arc root hf (mem_gapRays.mp ha).2.1 (mem_gapRays.mp ha).1
    (mem_gapRays.mp hb).2.1 a.finish_ne_start hki
  · exact fun _ h => hc.supporting ha h
  · rw [hab]
    exact fun _ h => hc.supporting hb h

/-- The vertices of the sector graph are all the directed chords, and
the winner arcs follow each selected polygon. -/
theorem convexPlanarArcs (hf : Function.Injective F) (hp : NoParallelChords F)
    (hc : CyclicConvexPoints F) : ConvexPlanarArcs F root :=
  ⟨gapRayLabel root hf hp, gapRayLabel_arc root hf hp hc⟩

/-- The arc certificate is available for any choice of one representative
direction in each sector. -/
theorem cyclicWinnerArcs_of_represents (hf : Function.Injective F) (hp : NoParallelChords F)
    (hc : CyclicConvexPoints F) (menu : ι → Finset (Fin n))
    (w : PlanarSector F root → ℝ × ℝ) (hw : ∀ x, PlanarRepresents F root x (w x)) :
    HasCyclicWinnerArcs (gapRayLabel root hf hp) menu (fun x => planarScore F (w x)) := by
  intro i e
  rw [← gapRayLabel_arc root hf hp hc]
  exact Set.ext fun x => ((hw x).wins_iff _ _).symm

/-- The polygon count is a lower bound for the actual winner responses,
even on a strategy adapted to the previous full vectors of shares. -/
theorem convexPlanarMenuLower (hn : 2 ≤ n) (hf : Function.Injective F)
    (hp : NoParallelChords F) (hc : CyclicConvexPoints F) (menu : ι → Finset (Fin n))
    (t : QueryTree ι (Fin n → ℝ) O) : ConvexPlanarMenuLower F root menu t := by
  choose w _ hw using planarSector_realized F root hf
  have harc := cyclicWinnerArcs_of_represents root hf hp hc menu w hw
  have he : planarWholeAnswers F root menu =
      wholeMenuShares (fun x => planarScore F (w x)) menu := by
    funext p i k
    exact congrArg (eventMass p) (Set.ext fun x => (hw x).wins_iff _ _)
  unfold ConvexPlanarMenuLower
  rw [he]
  exact adaptiveWholeMenuLower hn _ _ _ t harc.determined

end

end PlanarMenus.Architecture.Readout
