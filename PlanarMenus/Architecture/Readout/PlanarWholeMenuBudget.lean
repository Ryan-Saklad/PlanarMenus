module

public import PlanarMenus.Architecture.Readout.PlanarWholeMenuStatement
public import PlanarMenus.Architecture.Readout.PlanarArcDesign

/-! # A weighted bound for connected families of sector boundaries

For the classical unweighted hypergraph inequality see Martinsson and
Steiner, *Vertex-critical graphs far from edge-criticality*, Observation
2.4, doi:10.1017/S0963548324000324. Here each clique is replaced by a
star. Each boundary contributes its weight at least once, with repeated
appearances contributing at least one unit each.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open SimpleGraph Finset

variable {ι α : Type*} {n : ℕ}

theorem sectorCliqueGraph_adj {S : ι → Finset α} {u v : α} :
    (sectorCliqueGraph S).Adj u v ↔ u ≠ v ∧ ∃ i, u ∈ S i ∧ v ∈ S i := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rcases h.2 with h | ⟨i, hv, hu⟩
    · exact h
    · exact ⟨i, hu, hv⟩
  · exact fun h => ⟨h.1, Or.inl h.2⟩

variable [Fintype ι] [Fintype α]

/-- A set of size `t` can connect at most `t - 1` previously separate
components. Empty sets and repeated sets are allowed. -/
theorem sectorCliqueGraph_card {S : ι → Finset α} (hc : (sectorCliqueGraph S).Connected) :
    Fintype.card α ≤ (∑ i, ((S i).card - 1)) + 1 := by
  classical
  let center (i : ι) := if h : (S i).Nonempty then h.choose else Classical.choice hc.nonempty
  let spokes (i : ι) := (S i).erase (center i)
  let a (e : Σ i, ↥(spokes i)) := center e.1
  let b (e : Σ i, ↥(spokes i)) := e.2.val
  have reaches (i : ι) (x : α) (hx : x ∈ S i) :
      (sectorGraph a b).Reachable (center i) x := by
    by_cases h : x = center i
    · rw [h]
    · exact sectorGraph_reachable a b ⟨i, ⟨x, mem_erase.mpr ⟨h, hx⟩⟩⟩
  have hstar : (sectorGraph a b).Connected := by
    have : Nonempty α := hc.nonempty
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hc x y
    induction p with
    | nil => exact Reachable.rfl
    | cons h p ih =>
      obtain ⟨i, hx, hy⟩ := (sectorCliqueGraph_adj.mp h).2
      exact ((reaches i _ hx).symm.trans (reaches i _ hy)).trans ih
  obtain ⟨s, hs, _⟩ := sectorGraph_spanning_design hstar
  have nspokes (i : ι) : (spokes i).card = (S i).card - 1 := by
    by_cases h : (S i).Nonempty
    · exact card_erase_of_mem (by simpa only [center, dite_eq_left h] using h.choose_spec)
    · simp [spokes, not_nonempty_iff_eq_empty.mp h]
  rw [← hs]
  have h := card_le_univ s
  simp only [Fintype.card_sigma, Fintype.card_coe, nspokes] at h
  exact Nat.add_le_add_right h _

theorem weightedSectorBudget [Nontrivial α] (S : ι → Finset α) (weight : α → ℕ)
    (budget : ℕ) : WeightedSectorBudget S weight budget := by
  classical
  intro hw hb hc
  let extra (x : α) := weight x - 1
  have splitWeight (s : Finset α) : ∑ x ∈ s, weight x = (∑ x ∈ s, extra x) + s.card := by
    calc
      _ = ∑ x ∈ s, (extra x + 1) := sum_congr rfl fun x _ =>
        (Nat.sub_add_cancel (hw x)).symm
      _ = _ := by simp [sum_add_distrib]
  have cover : ∑ x, extra x ≤ ∑ i, ∑ x ∈ S i, extra x := by
    calc
      _ ≤ ∑ x, ∑ i, if x ∈ S i then extra x else 0 := by
        refine sum_le_sum fun x _ => ?_
        obtain ⟨_, h⟩ := hc.preconnected.exists_adj_of_nontrivial x
        obtain ⟨i, hi, _⟩ := (sectorCliqueGraph_adj.mp h).2
        have hle := single_le_sum (f := fun j => if x ∈ S j then extra x else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
        simpa only [ite_eq_left hi] using hle
      _ = _ := by rw [sum_comm]; simp only [← sum_filter, filter_mem_eq_inter, univ_inter]
  have per (i : ι) : (∑ x ∈ S i, extra x) + ((S i).card - 1) ≤ budget - 1 := by
    by_cases h : (S i).Nonempty
    · have hle := hb i
      rw [splitWeight] at hle
      have := h.card_pos
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  rw [splitWeight, card_univ]
  have htotal := sum_le_sum (s := univ) fun i _ => per i
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, Nat.mul_comm] at htotal
  have hcount := sectorCliqueGraph_card hc
  omega

/-- There are `n` segments at each gap from one through `n - 1`. -/
theorem twice_sum_forward_gaps (hn : 2 ≤ n) :
    (∑ e : GapRay n, e.gap) * 2 = n * n * (n - 1) := by
  have hd : (∑ d : Fin (n - 1), (d.val + 1)) * 2 = (n - 1) * n := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      add_mul, Fin.sum_univ_eq_sum_range (fun k => k), sum_range_id_mul_two, ← Nat.mul_add]
    congr 1
    omega
  rw [Fintype.sum_prod_type]
  simp only [GapRay.gap, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Nat.mul_assoc, hd]
  ring

theorem gapCount (hn : 2 ≤ n) (S : ι → Finset (GapRay n)) : GapCount S := by
  intro hb hc
  have : Nontrivial (GapRay n) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    exact lt_of_lt_of_le (by decide : 1 < 2 * 1) (Nat.mul_le_mul hn (by omega))
  have hw := weightedSectorBudget S GapRay.gap n (fun e => Nat.succ_pos _) hb hc
  have h : n * n * (n - 1) ≤ 2 * ((n - 1) * Fintype.card ι + 1) := by
    rw [← twice_sum_forward_gaps hn, Nat.mul_comm 2]
    exact Nat.mul_le_mul_right 2 hw
  refine ⟨h, ?_⟩
  unfold minimumWholeMenuCost
  split
  · omega
  split
  · subst n
    norm_num at h ⊢
    omega
  split
  · subst n
    norm_num at h ⊢
    omega
  have hsq : n * n ≤ 2 * Fintype.card ι := by
    by_contra! hlt
    have hmul := Nat.mul_le_mul_right (n - 1) (Nat.succ_le_of_lt hlt)
    have hn' : 3 ≤ n - 1 := by omega
    nlinarith
  omega

end PlanarMenus.Architecture.Readout
