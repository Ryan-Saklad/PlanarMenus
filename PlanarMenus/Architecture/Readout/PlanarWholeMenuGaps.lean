module

public import PlanarMenus.Architecture.Readout.PlanarWholeMenuStatement

/-! # Directed edges of an actual finite menu

Each edge owns its start and the unit steps before its finish. These
half-open intervals are disjoint. For a menu with at least two items they
partition the polygon, so the sum of forward gaps is exactly its size.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open scoped Fin.CommRing
open Finset

variable {n : ℕ}

/-- Specify a directed segment by its positive gap. -/
def GapRay.ofGap (x : Fin n) (d : ℕ) (hd : 0 < d) (hdn : d < n) : GapRay n :=
  (x, ⟨d - 1, by omega⟩)

@[simp] theorem GapRay.start_ofGap (x : Fin n) (d : ℕ) (hd : 0 < d) (hdn : d < n) :
    (GapRay.ofGap x d hd hdn).start = x := rfl

@[simp] theorem GapRay.gap_ofGap (x : Fin n) (d : ℕ) (hd : 0 < d) (hdn : d < n) :
    (GapRay.ofGap x d hd hdn).gap = d := Nat.sub_add_cancel hd

theorem GapRay.gap_pos (e : GapRay n) : 0 < e.gap := Nat.succ_pos _

theorem GapRay.gap_lt (e : GapRay n) : e.gap < n := by
  have := e.2.isLt
  unfold GapRay.gap
  omega

theorem GapRay.eq_of_start_gap {e f : GapRay n} (hs : e.start = f.start)
    (hg : e.gap = f.gap) : e = f :=
  Prod.ext hs (Fin.ext (Nat.succ.inj hg))

variable [NeZero n] {M : Finset (Fin n)} {e f : GapRay n}

theorem GapRay.finish_ne_start (e : GapRay n) : e.finish ≠ e.start := by
  intro h
  have hz : (e.gap : Fin n) = 0 := add_left_cancel (h.trans (add_zero e.start).symm)
  exact e.gap_pos.ne' ((Fin.val_cast_of_lt e.gap_lt).symm.trans (congrArg Fin.val hz))

theorem mem_gapRays :
    e ∈ gapRays M ↔ e.start ∈ M ∧ e.finish ∈ M ∧
      ∀ t : ℕ, 0 < t → t < e.gap → e.start + (t : Fin n) ∉ M := by
  classical
  simp only [gapRays, mem_filter, mem_univ, true_and]

theorem gap_le_of_mem (he : e ∈ gapRays M) {t : ℕ} (ht : 0 < t)
    (hmem : e.start + (t : Fin n) ∈ M) : e.gap ≤ t :=
  le_of_not_gt fun h => (mem_gapRays.mp he).2.2 t ht h hmem

theorem gapRay_eq_of_start (he : e ∈ gapRays M) (hf : f ∈ gapRays M)
    (hs : e.start = f.start) : e = f := by
  refine GapRay.eq_of_start_gap hs (le_antisymm ?_ ?_)
  · apply gap_le_of_mem he f.gap_pos
    rw [hs]
    exact (mem_gapRays.mp hf).2.1
  · apply gap_le_of_mem hf e.gap_pos
    rw [← hs]
    exact (mem_gapRays.mp he).2.1

/-- The outgoing edge from a selected item ends at the nearest different
selected item in the forward direction. -/
theorem exists_gapRay_from (hM : 2 ≤ M.card) {x : Fin n} (hx : x ∈ M) :
    ∃ e ∈ gapRays M, e.start = x := by
  have hne : (M.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hx]
    omega
  obtain ⟨y, hy, hmin⟩ := (M.erase x).exists_min_image (fun y => (y - x).val) hne
  obtain ⟨hyx, hyM⟩ := mem_erase.mp hy
  have hd : 0 < (y - x).val := Nat.pos_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr hyx))
  refine ⟨GapRay.ofGap x _ hd (y - x).isLt, mem_gapRays.mpr ?_, rfl⟩
  simp only [GapRay.start_ofGap, GapRay.finish, GapRay.gap_ofGap, Fin.cast_val_eq_self,
    add_sub_cancel, hx, hyM, true_and]
  intro t ht hlt hmem
  have ht' : t < n := lt_trans hlt (y - x).isLt
  have htx : x + (t : Fin n) ≠ x := by
    intro h
    have hz : (t : Fin n) = 0 := add_left_cancel (h.trans (add_zero x).symm)
    exact ht.ne' ((Fin.val_cast_of_lt ht').symm.trans (congrArg Fin.val hz))
  have h := hmin _ (mem_erase.mpr ⟨htx, hmem⟩)
  rw [add_sub_cancel_left, Fin.val_cast_of_lt ht'] at h
  exact hlt.not_ge h

/-- Points along an edge, including its start but excluding its finish. -/
abbrev GapCell (M : Finset (Fin n)) := Σ e : ↥(gapRays M), Fin e.val.gap

/-- The polygon vertex occupied by a given step along a menu edge. -/
def gapCellVertex (x : GapCell M) : Fin n := x.1.val.start + (x.2.val : Fin n)

private theorem gapCell_offset_le (he : e ∈ gapRays M) (hf : f ∈ gapRays M)
    {a b : ℕ} (ha : a < e.gap) (h : e.start + (a : Fin n) = f.start + (b : Fin n)) :
    a ≤ b := by
  by_contra! hlt
  have hs : e.start + ((a - b : ℕ) : Fin n) = f.start := by
    rw [Nat.cast_sub hlt.le, ← add_sub_assoc, h, add_sub_cancel_right]
  have hmem := (mem_gapRays.mp hf).1
  rw [← hs] at hmem
  have := gap_le_of_mem he (Nat.sub_pos_of_lt hlt) hmem
  omega

theorem gapCellVertex_injective : Function.Injective (gapCellVertex (M := M)) := by
  rintro ⟨⟨e, he⟩, a⟩ ⟨⟨f, hf⟩, b⟩ h
  change e.start + (a.val : Fin n) = f.start + (b.val : Fin n) at h
  have hab := le_antisymm (gapCell_offset_le he hf a.isLt h)
    (gapCell_offset_le hf he b.isLt h.symm)
  rw [hab] at h
  have hef := gapRay_eq_of_start he hf (add_right_cancel h)
  subst f
  exact congrArg (Sigma.mk (β := fun e : ↥(gapRays M) => Fin e.val.gap) ⟨e, he⟩) (Fin.ext hab)

/-- For every polygon vertex, the most recent selected item owns it. -/
theorem gapCellVertex_surjective (hM : 2 ≤ M.card) :
    Function.Surjective (gapCellVertex (M := M)) := by
  intro v
  obtain ⟨x, hx, hmin⟩ := M.exists_min_image (fun x => (v - x).val) (card_pos.mp (by omega))
  obtain ⟨e, he, hs⟩ := exists_gapRay_from hM hx
  have hlt : (v - x).val < e.gap := by
    by_contra! hle
    have hf : v - e.finish = (((v - x).val - e.gap : ℕ) : Fin n) := by
      rw [GapRay.finish, hs, Nat.cast_sub hle, Fin.cast_val_eq_self]
      abel
    have h := hmin _ (mem_gapRays.mp he).2.1
    rw [hf, Fin.val_cast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (v - x).isLt)] at h
    have := e.gap_pos
    omega
  refine ⟨⟨⟨e, he⟩, ⟨_, hlt⟩⟩, ?_⟩
  change e.start + ((v - x).val : Fin n) = v
  rw [hs, Fin.cast_val_eq_self, add_sub_cancel]

/-- Every selected item also has an incoming edge. -/
theorem exists_gapRay_to (hM : 2 ≤ M.card) {x : Fin n} (hx : x ∈ M) :
    ∃ e ∈ gapRays M, e.finish = x := by
  obtain ⟨⟨⟨e, he⟩, a⟩, ha⟩ := gapCellVertex_surjective hM (x - 1)
  change e.start + (a.val : Fin n) = x - 1 at ha
  have h : e.start + ((a.val + 1 : ℕ) : Fin n) = x := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ha, sub_add_cancel]
  have hg := le_antisymm (gap_le_of_mem he (Nat.succ_pos a.val) (h.symm ▸ hx)) a.isLt
  exact ⟨e, he, by rw [GapRay.finish, hg, h]⟩

theorem gapRay_eq_of_finish (he : e ∈ gapRays M) (hf : f ∈ gapRays M)
    (hs : e.finish = f.finish) : e = f := by
  let last (e : GapRay n) (he : e ∈ gapRays M) : GapCell M :=
    ⟨⟨e, he⟩, ⟨e.gap - 1, Nat.sub_lt e.gap_pos (by decide)⟩⟩
  have back (e : GapRay n) (he : e ∈ gapRays M) :
      gapCellVertex (last e he) = e.finish - 1 := by
    change e.start + ((e.gap - 1 : ℕ) : Fin n) = e.start + (e.gap : Fin n) - 1
    rw [Nat.cast_sub e.gap_pos, Nat.cast_one, add_sub_assoc]
  have eq : gapCellVertex (last e he) = gapCellVertex (last f hf) := by
    rw [back, back, hs]
  exact congrArg (fun c : GapCell M => c.1.val) (gapCellVertex_injective eq)

theorem exists_gapArc_of_mem (hM : 2 ≤ M.card) {x : Fin n} (hx : x ∈ M) :
    ∃ z : GapArc M, z.val.1.finish = x := by
  obtain ⟨e, he, h₁⟩ := exists_gapRay_to hM hx
  obtain ⟨f, hf, h₂⟩ := exists_gapRay_from hM hx
  exact ⟨⟨(e, f), he, hf, h₁.trans h₂.symm⟩, h₁⟩

theorem card_gapCell (M : Finset (Fin n)) :
    Fintype.card (GapCell M) = ∑ e ∈ gapRays M, e.gap := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_coe_sort]

theorem forward_gaps_le (M : Finset (Fin n)) : ∑ e ∈ gapRays M, e.gap ≤ n := by
  rw [← card_gapCell]
  exact (Fintype.card_le_of_injective _ gapCellVertex_injective).trans_eq (Fintype.card_fin n)

theorem forward_gaps_eq (hM : 2 ≤ M.card) : ∑ e ∈ gapRays M, e.gap = n := by
  rw [← card_gapCell]
  exact (Fintype.card_congr (Equiv.ofBijective _
    ⟨gapCellVertex_injective, gapCellVertex_surjective hM⟩)).trans (Fintype.card_fin n)

end PlanarMenus.Architecture.Readout
