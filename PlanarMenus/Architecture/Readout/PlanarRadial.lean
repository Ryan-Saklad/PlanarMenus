module

public import PlanarMenus.Architecture.Readout.PlanarOrientation
import Mathlib.Tactic

/-! # Inserting a surrounded label with one triangle per other label

Start with three positive turns around the label. Insert an additional
label between consecutive radial neighbours by splitting one turn. A
directed cut condition is convenient for maintaining the circuit.
This vertex insertion appears in the proof of Camion's tournament
theorem, e.g. M. DeVos, Digraphs, Theorem 5.13. The obstruction to
one-sided incidence is the rank-two Grassmann–Plücker relation, as
in F. Lazarus, Linear embeddings, Theorem 1.1, formula (2).
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset

variable {I : Type*} {F : I → ℝ × ℝ} {x a b c : I}

/-- The directed turns propagate every predicate from one vertex to
every other. This condition is preserved by splitting a turn. -/
private structure RadialCircuit (F : I → ℝ × ℝ) (x : I)
    (S : Finset I) (T : Finset (I × I)) : Prop where
  count : T.card ≤ S.card
  valid : ∀ e ∈ T, e.1 ∈ S ∧ e.2 ∈ S ∧ 0 < planarTurn F x e.1 e.2
  reach : ∀ P : I → Prop, (∀ i j, (i,j) ∈ T → P i → P j) →
    ∀ i ∈ S, ∀ j ∈ S, P i → P j

private theorem RadialCircuit.cover {S : Finset I} {T : Finset (I × I)}
    (h : RadialCircuit F x S T) (hs : S.Nontrivial) : RadialMenuCover F x S := by
  refine ⟨T, h.count, h.valid, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hji⟩ := hs.exists_ne i
    by_contra! hn
    exact hji (h.reach (fun z => z = i)
      (fun u v he hu => False.elim (hn v (hu ▸ he))) i hi j hj rfl)
  · intro j hj
    obtain ⟨i, hi, hij⟩ := hs.exists_ne j
    by_contra! hn
    exact h.reach (fun z => z ≠ j)
      (fun u v he _ hv => hn u (hv ▸ he)) i hi j hj hij rfl

private theorem RadialTriangle.weighted {v : I} (h : RadialTriangle F x a b c) :
    ¬ (0 < planarTurn F x a v ∧ 0 < planarTurn F x b v ∧ 0 < planarTurn F x c v) ∧
    ¬ (0 < planarTurn F x v a ∧ 0 < planarTurn F x v b ∧ 0 < planarTurn F x v c) := by
  have hz : planarTurn F x b c * planarTurn F x a v +
      planarTurn F x c a * planarTurn F x b v +
      planarTurn F x a b * planarTurn F x c v = 0 := by
    unfold planarTurn
    ring
  refine ⟨?_, ?_⟩
  · rintro ⟨ha, hb, hc⟩
    exact (add_pos (add_pos (mul_pos h.2.1 ha) (mul_pos h.2.2 hb)) (mul_pos h.1 hc)).ne' hz
  · rintro ⟨ha, hb, hc⟩
    rw [planarTurn_swap F x v a, neg_pos] at ha
    rw [planarTurn_swap F x v b, neg_pos] at hb
    rw [planarTurn_swap F x v c, neg_pos] at hc
    exact (add_neg (add_neg (mul_neg_of_pos_of_neg h.2.1 ha)
      (mul_neg_of_pos_of_neg h.2.2 hb)) (mul_neg_of_pos_of_neg h.1 hc)).ne hz

private theorem RadialCircuit.can_split (hp : NoParallelChords F)
    {S : Finset I} {T : Finset (I × I)} (h : RadialCircuit F x S T)
    (hx : x ∉ S) (hr : RadialTriangle F x a b c) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    {v : I} (hv : v ∉ S) (hvx : v ≠ x) :
    ∃ i j, (i,j) ∈ T ∧ 0 < planarTurn F x i v ∧ 0 < planarTurn F x v j := by
  let P (u : I) := 0 < planarTurn F x u v
  have either (u : I) (hu : u ∈ S) : P u ∨ 0 < planarTurn F x v u :=
    hp.turn_or (fun h => hx (h.symm ▸ hu)) (fun h => hv (h ▸ hu)) hvx
  by_contra! hn
  have monotone (i j : I) (hij : (i,j) ∈ T) (hi : P i) : P j :=
    (either j (h.valid _ hij).2.1).resolve_right (not_lt_of_ge (hn i j hij hi))
  have hreach := h.reach P monotone
  by_cases h' : P a
  · exact (hr.weighted (v := v)).1 ⟨h', hreach a ha b hb h', hreach a ha c hc h'⟩
  · exact (hr.weighted (v := v)).2 ⟨(either a ha).resolve_left h',
      (either b hb).resolve_left (fun h => h' (hreach b hb a ha h)),
      (either c hc).resolve_left (fun h => h' (hreach c hc a ha h))⟩

private theorem RadialCircuit.split [DecidableEq I]
    {S : Finset I} {T : Finset (I × I)} (h : RadialCircuit F x S T)
    {v : I} (hv : v ∉ S) {i j : I} (hij : (i,j) ∈ T)
    (hi : 0 < planarTurn F x i v) (hj : 0 < planarTurn F x v j) :
    ∃ U, RadialCircuit F x (insert v S) U := by
  let U := insert (i,v) (insert (v,j) (T.erase (i,j)))
  obtain ⟨hiS, hjS, _⟩ := h.valid _ hij
  refine ⟨U, ?_, ?_, ?_⟩
  · have hle := (card_insert_le (i,v) (insert (v,j) (T.erase (i,j)))).trans
      (Nat.succ_le_succ (card_insert_le (v,j) (T.erase (i,j))))
    rw [card_erase_of_mem hij] at hle
    rw [card_insert_of_notMem hv]
    have hpos := card_pos.mpr (show T.Nonempty from ⟨_, hij⟩)
    have := h.count
    unfold U
    omega
  · intro e he
    simp only [U, mem_insert, mem_erase] at he
    rcases he with rfl | rfl | ⟨_, he⟩
    · exact ⟨mem_insert_of_mem hiS, mem_insert_self _ _, hi⟩
    · exact ⟨mem_insert_self _ _, mem_insert_of_mem hjS, hj⟩
    · obtain ⟨hu, hw, hturn⟩ := h.valid e he
      exact ⟨mem_insert_of_mem hu, mem_insert_of_mem hw, hturn⟩
  · intro P mono
    have h₁ := mono i v (by simp [U])
    have h₂ := mono v j (by simp [U])
    have old (u w : I) (he : (u,w) ∈ T) : P u → P w := by
      by_cases eq : (u,w) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact fun hu => h₂ (h₁ hu)
      · exact mono u w (by simp [U, he, eq])
    have reach := h.reach P old
    intro u hu₀ w hw₀
    rcases mem_insert.mp hu₀ with rfl | hu <;> rcases mem_insert.mp hw₀ with rfl | hw
    · exact id
    · exact fun hv => reach j hjS w hw (h₂ hv)
    · exact fun hu' => h₁ (reach u hu i hiS hu')
    · exact reach u hu w hw

/-- Every finite set containing a triangle around x admits at most one
positive directed turn per point covering all incoming and outgoing
incidences. -/
theorem radialMenuCover (hp : NoParallelChords F) {S : Finset I} (hx : x ∉ S)
    (hr : RadialTriangle F x a b c) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    RadialMenuCover F x S := by
  classical
  have hab := (planarTurn_ne hr.1).2.1
  have hbc := (planarTurn_ne hr.2.1).2.1
  have hca := (planarTurn_ne hr.2.2).2.1
  let A : Finset I := {a,b,c}
  have hs : A ⊆ S := by simp [A, insert_subset_iff, singleton_subset_iff, ha, hb, hc]
  have hxA : x ∉ A := fun h => hx (hs h)
  have hA (R : Finset I) (hR : x ∉ R) : ∃ T, RadialCircuit F x (A ∪ R) T := by
    induction R using Finset.induction_on with
    | empty =>
      rw [union_empty]
      let B : Finset (I × I) := {(a,b),(b,c),(c,a)}
      refine ⟨B, ?_, ?_, ?_⟩
      · have he : A.card = 3 := by simp [A, hab, hbc, hca.symm]
        rw [he]
        exact card_le_three
      · intro e he
        simp only [B, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨by simp [A], by simp [A], hr.1⟩
        · exact ⟨by simp [A], by simp [A], hr.2.1⟩
        · exact ⟨by simp [A], by simp [A], hr.2.2⟩
      · intro P h
        have h₁ := h a b (by simp [B])
        have h₂ := h b c (by simp [B])
        have h₃ := h c a (by simp [B])
        intro i hi j hj
        simp only [A, mem_insert, mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> tauto
    | @insert v R hv ih =>
      have hx' : x ≠ v ∧ x ∉ R := by simpa using hR
      obtain ⟨T, ht⟩ := ih hx'.2
      rw [union_insert]
      by_cases hv' : v ∈ A ∪ R
      · rw [insert_eq_of_mem hv']
        exact ⟨_, ht⟩
      · obtain ⟨i, j, hij, hi, hj⟩ := ht.can_split hp (by simp [hxA, hx'.2]) hr
          (by simp [A]) (by simp [A]) (by simp [A]) hv' hx'.1.symm
        exact ht.split hv' hij hi hj
  obtain ⟨T, ht⟩ := hA S hx
  rw [union_eq_right.mpr hs] at ht
  exact ht.cover ⟨a, ha, b, hb, hab⟩

end PlanarMenus.Architecture.Readout
