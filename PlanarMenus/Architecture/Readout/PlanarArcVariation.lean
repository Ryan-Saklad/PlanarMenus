module

public import PlanarMenus.Architecture.Readout.PlanarArcVariationStatement
public import PlanarMenus.Architecture.Readout.PlanarArc
import PlanarMenus.Foundations.Probability.TotalVariationTests
import PlanarMenus.Foundations.Sequence.WeightedWalk
import Mathlib.Tactic

/-! # The sharp total-variation modulus for arc measurements

Anchoring at one boundary bounds each feasible potential by graph
distance. Scaling the maximizing potential gives the sharp linear bound
until the total variation reaches one. Padding its positive and negative
differences with the same remaining probability mass proves attainment.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset SimpleGraph PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Sequence

noncomputable section

variable {ι α : Type*} [LinearOrder α] [Fintype α]

theorem sectorRank_next (x : α) :
    (sectorRank α (sectorNext x)).val =
      if (sectorRank α x).val + 1 < Fintype.card α then (sectorRank α x).val + 1 else 0 := by
  rw [sectorNext, OrderIso.apply_symm_apply]
  suffices h : ∀ (n : ℕ) (i : Fin n), (finRotate n i).val =
      if i.val + 1 < n then i.val + 1 else 0 from h _ _
  intro n i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]
    have hi := i.isLt
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

theorem sectorArc_next [Nontrivial α] (x : α) : sectorArc x (sectorNext x) = {x} := by
  have hcard := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial α)
  have hnext := sectorRank_next x
  have hx := (sectorRank α x).isLt
  have cmp (u v : α) : u ≤ v ↔ (sectorRank α u).val ≤ (sectorRank α v).val :=
    (sectorRank α).le_iff_le.symm
  have lt (u v : α) : u < v ↔ (sectorRank α u).val < (sectorRank α v).val :=
    (sectorRank α).lt_iff_lt.symm
  have eq (u v : α) : u = v ↔ (sectorRank α u).val = (sectorRank α v).val :=
    ⟨fun h => h ▸ rfl, fun h => (sectorRank α).injective (Fin.ext h)⟩
  ext y
  have hy := (sectorRank α y).isLt
  by_cases h : x ≤ sectorNext x
  · rw [sectorArc, ite_eq_left h, Set.mem_Ico, Set.mem_singleton_iff, cmp, lt, eq]
    rw [cmp] at h
    split at hnext <;> omega
  · rw [sectorArc, ite_eq_right h, Set.mem_union, Set.mem_Ici, Set.mem_Iio,
      Set.mem_singleton_iff, cmp, lt, eq]
    rw [cmp] at h
    split at hnext <;> omega

section Bounds

variable [Nonempty α] {G : SimpleGraph α}

/-- Graph distance controls the difference of any feasible potential. -/
theorem sectorPotential_le_dist {f : α → ℝ} (hf : f ∈ sectorPotentials G)
    {x y : α} (h : G.Reachable x y) : |f x - f y| ≤ (G.dist x y : ℝ) := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  rw [← hw, ← mul_one (w.length : ℝ), ← orientedWalkCost_const]
  exact le_orientedWalkCost_of_triangle (fun x y : ℝ => |x - y|) f
    (by simp) abs_sub_le hf.2 w

theorem sectorPotentials_compact (hc : G.Connected) : IsCompact (sectorPotentials G) := by
  let z : α := univ.min' univ_nonempty
  let r (x : α) : ℝ := G.dist x z
  apply (isCompact_univ_pi (fun x => isCompact_Icc (a := -r x)
    (b := r x))).of_isClosed_subset
  · change IsClosed ({f : α → ℝ | f z = 0} ∩
      {f | ∀ x y, G.Adj x y → |f x - f y| ≤ 1})
    refine (isClosed_eq (continuous_apply z) continuous_const).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (((continuous_apply x).sub (continuous_apply y)).abs) continuous_const
  · intro f hf x _
    have h := sectorPotential_le_dist hf (hc x z)
    have hz : f z = 0 := hf.1
    rw [hz, sub_zero] at h
    exact abs_le.mp h

theorem sectorVariationFactor_max (hc : G.Connected) :
    IsGreatest (sectorOscillation '' sectorPotentials G) (sectorVariationFactor G) := by
  have hzero : (0 : α → ℝ) ∈ sectorPotentials G := by simp [sectorPotentials]
  have hcont : Continuous (sectorOscillation (α := α)) :=
    (continuous_finsetSum _ fun x _ =>
      ((continuous_apply x).sub (continuous_apply (sectorNext x))).abs).div_const 2
  obtain ⟨f, hf, hmax⟩ := (sectorPotentials_compact hc).exists_isMaxOn
    ⟨0, hzero⟩ hcont.continuousOn
  have h : IsGreatest (sectorOscillation '' sectorPotentials G) (sectorOscillation f) := by
    refine ⟨⟨f, hf, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hmax hg
  rwa [sectorVariationFactor, h.csSup_eq]

theorem sectorVariationFactor_le_dist_sum (hc : G.Connected) :
    sectorVariationFactor G ≤ (∑ x, (G.dist x (sectorNext x) : ℝ)) / 2 := by
  obtain ⟨f, hf, eq⟩ := (sectorVariationFactor_max hc).1
  rw [← eq, sectorOscillation]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => sectorPotential_le_dist hf (hc x _))
    (by norm_num)

theorem sectorVariationFactor_le_of_dist (hc : G.Connected) {D : ℕ}
    (hd : ∀ x y, G.dist x y ≤ D) :
    sectorVariationFactor G ≤ (Fintype.card α : ℝ) * D / 2 := by
  refine (sectorVariationFactor_le_dist_sum hc).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  calc
    _ ≤ ∑ _ : α, (D : ℝ) := sum_le_sum fun x _ => by exact_mod_cast hd x (sectorNext x)
    _ = _ := by simp

theorem half_card_le_sectorVariationFactor (hc : G.Connected) (he : Even (Fintype.card α)) :
    (Fintype.card α : ℝ) / 2 ≤ sectorVariationFactor G := by
  let f (x : α) : ℝ := if (sectorRank α x).val % 2 = 0 then 0 else 1
  have hf : f ∈ sectorPotentials G := by
    constructor
    · let z : Fin (Fintype.card α) := ⟨0, Fintype.card_pos⟩
      have h := (sectorRank α).monotone (min'_le univ _ (mem_univ ((sectorRank α).symm z)))
      rw [OrderIso.apply_symm_apply] at h
      have hval : (sectorRank α (univ.min' univ_nonempty)).val = 0 := Nat.eq_zero_of_le_zero h
      simp [f, hval]
    · intro x y _
      dsimp [f]
      split_ifs <;> norm_num
  have step (x : α) : |f x - f (sectorNext x)| = 1 := by
    have h := sectorRank_next x
    have hx := (sectorRank α x).isLt
    have he' := Nat.even_iff.mp he
    dsimp [f]
    split_ifs <;> norm_num <;> split at h <;> omega
  have h := (sectorVariationFactor_max hc).2 ⟨f, hf, rfl⟩
  simpa [sectorOscillation, step] using h

end Bounds

theorem sectorOscillation_smul (c : ℝ) (f : α → ℝ) :
    sectorOscillation (c • f) = |c| * sectorOscillation f := by
  simp only [sectorOscillation, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, ← mul_sum,
    mul_div_assoc]

variable [Nontrivial α] {a b : ι → α} {p q : α → ℝ} {ε : ℝ}

theorem sectorOscillation_contrast (hp : IsProbVec p) (hq : IsProbVec q) :
    sectorOscillation (sectorTails (p - q)) = totalVariation p q := by
  unfold sectorOscillation totalVariation
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sectorArc_contrast hp hq, sectorArc_next, eventMass_singleton, eventMass_singleton]

/-- Every potential whose cyclic variation is at most two is realized
by a pair of probability laws. The same leftover mass can be added to
both the positive and negative parts of the induced signed vector. -/
theorem realize_sectorPotential (f : α → ℝ) (hf : sectorOscillation f ≤ 1) :
    ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧
      (∀ u v, eventMass p (sectorArc u v) - eventMass q (sectorArc u v) = f u - f v) ∧
      totalVariation p q = sectorOscillation f := by
  obtain ⟨d, hd, step⟩ := sectorArc_of_potential f
  have htv : totalVariation d 0 = sectorOscillation f := by
    unfold totalVariation sectorOscillation
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have hx := sectorArc_mass d x (sectorNext x)
    rw [sectorArc_next, eventMass_singleton, step, hd, ite_self, add_zero] at hx
    rw [Pi.zero_apply, sub_zero, hx]
  have hmass : ∑ x, d x = ∑ x, (0 : α → ℝ) x := by simp [hd]
  have hpos : (∑ x, max (d x) 0) = sectorOscillation f := by
    simpa only [Pi.zero_apply, sub_zero] using
      (totalVariation_eq_sum_max_sub hmass).symm.trans htv
  have hneg : (∑ x, max (-d x) 0) = sectorOscillation f := by
    simpa only [Pi.zero_apply, zero_sub] using
      (totalVariation_eq_sum_max_sub hmass.symm).symm.trans ((totalVariation_comm 0 d).trans htv)
  let z : α := univ.min' univ_nonempty
  let pad (x : α) := if x = z then 1 - sectorOscillation f else 0
  have hpad (x : α) : 0 ≤ pad x := by
    unfold pad
    split
    · exact sub_nonneg.mpr hf
    · exact le_rfl
  have hsum : ∑ x, pad x = 1 - sectorOscillation f := by simp [pad]
  let p (x : α) := max (d x) 0 + pad x
  let q (x : α) := max (-d x) 0 + pad x
  have hp : IsProbVec p := ⟨fun x => add_nonneg (le_max_right _ _) (hpad x), by
    simp only [p, sum_add_distrib, hpos, hsum, add_sub_cancel]⟩
  have hq : IsProbVec q := ⟨fun x => add_nonneg (le_max_right _ _) (hpad x), by
    simp only [q, sum_add_distrib, hneg, hsum, add_sub_cancel]⟩
  have hpq : p - q = d := by
    ext x
    simp only [Pi.sub_apply, p, q, add_sub_add_right_eq_sub]
    rcases le_total 0 (d x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  refine ⟨p, q, hp, hq, fun u v => ?_, ?_⟩
  · rw [sectorArc_contrast hp hq, hpq, step]
  · rw [← htv, ← hpq]
    simp only [totalVariation, Pi.zero_apply, Pi.sub_apply, sub_zero]

theorem sectorVariation_upper (hc : (sectorGraph a b).Connected) (hε : 0 ≤ ε)
    (hp : IsProbVec p) (hq : IsProbVec q) (he : ArcErrorLE a b p q ε) :
    totalVariation p q ≤ min 1 (sectorVariationFactor (sectorGraph a b) * ε) := by
  refine le_min (totalVariation_le_one hp hq) ?_
  rcases hε.eq_or_lt with h | h
  · subst ε
    have hpq := arcsIdentify_of_connected hc p q hp hq
      fun i => sub_eq_zero.mp (abs_nonpos_iff.mp (he i))
    simp [hpq, totalVariation]
  let f := sectorTails (p - q)
  have hedge (i : ι) : |f (a i) - f (b i)| ≤ ε := (sectorArc_contrast hp hq _ _) ▸ he i
  have hf : ε⁻¹ • f ∈ sectorPotentials (sectorGraph a b) := by
    constructor
    · simp only [Pi.smul_apply, smul_eq_mul, f, sectorTails_min, Pi.sub_apply, sum_sub_distrib,
        hp.sum_eq_one, hq.sum_eq_one, sub_self, mul_zero]
    · intro x y hxy
      have hbound : |f x - f y| ≤ ε := by
        rcases hxy.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
        · exact hedge i
        · rw [abs_sub_comm]
          exact hedge i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr h)]
      exact (mul_le_mul_of_nonneg_left hbound (inv_pos.mpr h).le).trans_eq (inv_mul_cancel₀ h.ne')
  have hmax := (sectorVariationFactor_max hc).2 ⟨_, hf, rfl⟩
  rw [sectorOscillation_smul, abs_of_pos (inv_pos.mpr h), show f = sectorTails (p - q) from rfl,
    sectorOscillation_contrast hp hq, ← div_eq_inv_mul] at hmax
  exact (div_le_iff₀ h).mp hmax

theorem sectorVariation_attained (hc : (sectorGraph a b).Connected) (hε : 0 ≤ ε) :
    ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧ ArcErrorLE a b p q ε ∧
      totalVariation p q = min 1 (sectorVariationFactor (sectorGraph a b) * ε) := by
  let C := sectorVariationFactor (sectorGraph a b)
  obtain ⟨f, hf, hvalue⟩ := (sectorVariationFactor_max hc).1
  obtain ⟨t, ht, hle, he⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ ε ∧ t * C = min 1 (C * ε) := by
    rcases le_total (C * ε) 1 with h | h
    · exact ⟨ε, hε, le_rfl, by rw [min_eq_right h, mul_comm]⟩
    · have hC : 0 < C := pos_of_mul_pos_left (zero_lt_one.trans_le h) hε
      exact ⟨1 / C, by positivity, (div_le_iff₀ hC).mpr (by rwa [mul_comm]),
        by rw [div_mul_cancel₀ _ hC.ne', min_eq_left h]⟩
  have hv : sectorOscillation (t • f) = min 1 (C * ε) := by
    rw [sectorOscillation_smul, abs_of_nonneg ht, hvalue]
    exact he
  obtain ⟨p, q, hp, hq, hdiff, htv⟩ := realize_sectorPotential (t • f)
    (hv.trans_le (min_le_left _ _))
  refine ⟨p, q, hp, hq, fun i => ?_, htv.trans hv⟩
  have edge : |f (a i) - f (b i)| ≤ 1 := by
    by_cases h : a i = b i
    · simp [h]
    · exact hf.2 _ _ ⟨h, Or.inl ⟨i, rfl, rfl⟩⟩
  rw [hdiff, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left edge ht).trans (by simpa only [mul_one] using hle)

theorem sectorVariationModulus (a b : ι → α) : SectorVariationModulus a b := by
  dsimp only [SectorVariationModulus]
  intro hc
  refine ⟨sectorVariationFactor_max hc, half_card_le_sectorVariationFactor hc,
    sectorVariationFactor_le_dist_sum hc, fun ε hε =>
      ⟨sectorVariation_attained hc hε, ?_⟩⟩
  rintro _ ⟨p, q, hp, hq, he, rfl⟩
  exact sectorVariation_upper hc hε hp hq he

end

end PlanarMenus.Architecture.Readout
