module

public import PlanarMenus.Architecture.Readout.PlanarOrientationStatement
import Mathlib.Tactic

/-! # Convex order or a surrounded point

The test uses signed areas alone. In the absence of any surrounded
point, the orientations of pairs at a fixed pivot form a strict total
order. Every triple sorted by this order has positive orientation.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

variable {I : Type*} (F : I → ℝ × ℝ)

@[simp] theorem planarTurn_first (a b : I) : planarTurn F a a b = 0 := by
  simp [planarTurn]

@[simp] theorem planarTurn_last (a b : I) : planarTurn F a b b = 0 := by
  unfold planarTurn
  ring

@[simp] theorem planarTurn_repeat (a b : I) : planarTurn F a b a = 0 := by
  simp [planarTurn]

theorem planarTurn_cycle (a b c : I) : planarTurn F a b c = planarTurn F b c a := by
  unfold planarTurn
  ring

theorem planarTurn_swap (a b c : I) : planarTurn F a b c = -planarTurn F a c b := by
  unfold planarTurn
  ring

variable {F}

theorem planarTurn_ne {a b c : I} (h : 0 < planarTurn F a b c) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h

theorem NoParallelChords.turn_or (hp : NoParallelChords F) {a b c : I}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    0 < planarTurn F a b c ∨ 0 < planarTurn F a c b := by
  have hn : planarTurn F a b c ≠ 0 := by
    intro ht
    rcases hp ⟨(b,a), hab.symm⟩ ⟨(c,a), hca⟩ ht with he | he
    · exact hbc (congrArg (fun e => e.val.1) he)
    · exact hab.symm (congrArg Prod.fst he)
  rcases lt_or_gt_of_ne hn with h | h
  · exact Or.inr (by rw [planarTurn_swap, neg_pos]; exact h)
  · exact Or.inl h

private def radialOrder {S : Finset I} (F : I → ℝ × ℝ) (a : I) (i j : S) : Prop :=
  j.val ≠ a ∧ (i.val = a ∨ 0 < planarTurn F a i j)

private theorem radial_total {S : Finset I} (hp : NoParallelChords F)
    (a : I) (ha : a ∈ S)
    (h : ¬∃ x ∈ S, ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, RadialTriangle F x i j k) :
    IsStrictTotalOrder S (radialOrder F a) where
  irrefl i := by simp [radialOrder]
  toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {i j} => by
    by_cases hij : i.val = j.val
    · exact Or.inr (Or.inl (Subtype.ext hij))
    by_cases hi : i.val = a
    · exact Or.inl ⟨fun hj => hij (hi.trans hj.symm), Or.inl hi⟩
    by_cases hj : j.val = a
    · exact Or.inr (Or.inr ⟨hi, Or.inl hj⟩)
    rcases hp.turn_or (Ne.symm hi) hij hj with h' | h'
    · exact Or.inl ⟨hj, Or.inr h'⟩
    · exact Or.inr (Or.inr ⟨hi, Or.inr h'⟩)
  trans i j k hij hjk := by
    refine ⟨hjk.1, ?_⟩
    by_cases hi : i.val = a
    · exact Or.inl hi
    right
    have ht := hij.2.resolve_left hi
    have hu := hjk.2.resolve_left hij.1
    have hik : i.val ≠ k.val := by
      intro he
      rw [← he, planarTurn_swap] at hu
      exact (not_lt_of_ge ht.le) (neg_pos.mp hu)
    rcases hp.turn_or (Ne.symm hi) hik hjk.1 with hv | hv
    · exact hv
    · exact False.elim (h ⟨a, ha, i, i.2, j, j.2, k, k.2, ht, hu, hv⟩)

/-- Either one can sort the labels in convex order or some label sees
a directed triangle among the other labels. -/
theorem planarOrderOrTriangle (hp : NoParallelChords F) {S : Finset I}
    (hs : S.Nonempty) : PlanarOrderOrTriangle F S := by
  classical
  unfold PlanarOrderOrTriangle
  apply or_iff_not_imp_right.mpr
  intro h
  obtain ⟨a, ha⟩ := hs
  let : IsStrictTotalOrder S (radialOrder F a) := radial_total hp a ha h
  let : LinearOrder S := linearOrderOfSTO (radialOrder F a)
  let e : Fin S.card ≃o S := Fintype.orderIsoFinOfCardEq S (Fintype.card_coe S)
  refine ⟨e.toEquiv, ?_⟩
  intro i j k hij hjk
  have ht : radialOrder F a (e i) (e j) := e.strictMono hij
  have hu : radialOrder F a (e j) (e k) := e.strictMono hjk
  have hl : 0 < planarTurn F a (e j) (e k) := hu.2.resolve_left ht.1
  by_cases hi : (e i).val = a
  · change 0 < planarTurn F (e i) (e j) (e k)
    rw [hi]
    exact hl
  have hr := ht.2.resolve_left hi
  rcases hp.turn_or (planarTurn_ne hr).2.1 (planarTurn_ne hl).2.1
      (fun he => (hij.trans hjk).ne' (e.injective (Subtype.ext he))) with good | bad
  · exact good
  · have h₁ : 0 < planarTurn F (e j) a (e i) := by rw [planarTurn_cycle]; exact hr
    have h₂ : 0 < planarTurn F (e j) (e i) (e k) := by rw [planarTurn_cycle]; exact bad
    have h₃ : 0 < planarTurn F (e j) (e k) a := by rw [← planarTurn_cycle]; exact hl
    exact False.elim (h ⟨e j, (e j).2, a, ha, e i, (e i).2, e k, (e k).2, h₁, h₂, h₃⟩)

end PlanarMenus.Architecture.Readout
