module

public import PlanarMenus.Architecture.Readout.PlanarArcStatement
import PlanarMenus.Foundations.Sequence.WeightedWalk
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! # Identification from cyclically consecutive reports

At fixed total mass the cumulative transformation turns a circular-ones
matrix into an incidence matrix. This is the transformation of Bartholdi,
Orlin and Ratliff, as in Eisenbrand, Oriolo, Stauffer and Ventura,
*The stable set polytope of quasi-line graphs*, p. 56, equations (6)–(7).
Here the coordinates are suffix sums, so a report discrepancy is the
potential at its first endpoint minus the potential at its second.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open PlanarMenus.Foundations.Probability PlanarMenus.Foundations.Sequence
open SimpleGraph Finset

noncomputable section

variable {ι α : Type*} [LinearOrder α] [Fintype α]

/-- Cumulative sector masses starting at each boundary, without wrapping. -/
def sectorTails : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun p x := eventMass p (Set.Ici x)
  map_add' p q := by
    classical
    ext x
    simp only [Pi.add_apply, eventMass_eq_sum_filter, sum_add_distrib]
  map_smul' c p := by
    classical
    ext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, eventMass_eq_sum_filter, mul_sum]

theorem sectorTails_apply (p : α → ℝ) (u : α) :
    sectorTails p u = eventMass p (Set.Ici u) := rfl

theorem sectorTails_injective :
    Function.Injective (sectorTails (α := α)) := by
  classical
  intro p q hpq
  by_contra h
  let s := univ.filter fun i => p i ≠ q i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image id hs
  have heq := congrFun hpq x
  simp only [sectorTails_apply, eventMass_def, Set.mem_Ici] at heq
  have hn : (∑ i, ((if x ≤ i then p i else 0) - (if x ≤ i then q i else 0))) = 0 := by
    rw [sum_sub_distrib, heq, sub_self]
  rw [sum_eq_single x] at hn
  · exact (mem_filter.mp hx).2 (by simpa [sub_eq_zero] using hn)
  · intro y _ hy
    by_cases hxy : x ≤ y
    · have hh : p y = q y := by
        by_contra hh
        exact hy (le_antisymm (hmax y (mem_filter.mpr ⟨mem_univ _, hh⟩)) hxy)
      simp [hh]
    · simp [hxy]
  · simp

theorem sectorTails_min [Nonempty α] (p : α → ℝ) :
    sectorTails p (univ.min' univ_nonempty) = ∑ x, p x := by
  classical
  rw [sectorTails_apply, show Set.Ici (univ.min' univ_nonempty : α) = Set.univ from
    Set.eq_univ_of_forall fun x => min'_le _ _ (mem_univ x), eventMass_univ]

/-- The only dependence on where the list is cut is a known total-mass term. -/
theorem sectorArc_mass (p : α → ℝ) (u v : α) :
    eventMass p (sectorArc u v) = sectorTails p u - sectorTails p v +
      (if u ≤ v then 0 else ∑ x, p x) := by
  classical
  rw [sectorTails_apply, sectorTails_apply]
  by_cases huv : u ≤ v
  · rw [sectorArc, ite_eq_left huv, ite_eq_left huv, add_zero, eventMass_def, eventMass_def,
      eventMass_def, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    simp only [Set.mem_Ico, Set.mem_Ici]
    rcases le_or_gt v x with vx | xv
    · simp [vx, huv.trans vx, not_lt.mpr vx]
    · simp [xv, not_le.mpr xv]
  · rw [sectorArc, ite_eq_right huv, ite_eq_right huv, eventMass_def, eventMass_def,
      eventMass_def, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iio]
    rcases le_or_gt v x with vx | xv
    · simp [vx, not_lt.mpr vx]
    · simp [xv, not_le.mpr xv, not_le.mpr (xv.trans (lt_of_not_ge huv))]

/-- A comparison of two sector laws cancels the wraparound term. -/
theorem sectorArc_contrast {p q : α → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) (u v : α) :
    eventMass p (sectorArc u v) - eventMass q (sectorArc u v) =
    sectorTails (p - q) u - sectorTails (p - q) v := by
  rw [sectorArc_mass, sectorArc_mass, hp.sum_eq_one, hq.sum_eq_one, map_sub]
  simp only [Pi.sub_apply]
  ring

/-- Every potential difference specifies the arc masses of a zero-sum vector. -/
theorem sectorArc_of_potential [Nonempty α] (f : α → ℝ) :
    ∃ d : α → ℝ, (∑ x, d x) = 0 ∧
      ∀ u v, sectorTails d u - sectorTails d v = f u - f v := by
  let z : α := univ.min' univ_nonempty
  obtain ⟨d, hd⟩ := LinearMap.surjective_of_injective sectorTails_injective
    (fun x => f x - f z)
  refine ⟨d, ?_, ?_⟩
  · rw [← sectorTails_min, hd]
    exact sub_self _
  · intro u v
    rw [hd]
    ring

variable {a b : ι → α} {p q : α → ℝ} {ε : ℝ}

/-- Along a path of report endpoints the errors add. This applies separately
inside each connected component. -/
theorem sectorArc_error_le_dist (hp : IsProbVec p) (hq : IsProbVec q)
    (herr : ArcErrorLE a b p q ε) {u v : α} (h : (sectorGraph a b).Reachable u v) :
    |eventMass p (sectorArc u v) - eventMass q (sectorArc u v)| ≤
      (sectorGraph a b).dist u v * ε := by
  have hpair (i : ι) : |sectorTails (p - q) (a i) - sectorTails (p - q) (b i)| ≤ ε :=
    (sectorArc_contrast hp hq _ _) ▸ herr i
  have hedge (x y : α) (hxy : (sectorGraph a b).Adj x y) :
      |sectorTails (p - q) x - sectorTails (p - q) y| ≤ ε := by
    rcases hxy.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact hpair i
    · rw [abs_sub_comm]; exact hpair i
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  rw [sectorArc_contrast hp hq, ← hw, ← orientedWalkCost_const]
  exact le_orientedWalkCost_of_triangle (fun x y : ℝ => |x - y|) (sectorTails (p - q))
    (by simp) abs_sub_le hedge w

theorem arcsIdentify_of_connected (hc : (sectorGraph a b).Connected) :
    ArcsIdentify a b := by
  have := hc.nonempty
  intro p q hp hq he
  have herr : ArcErrorLE a b p q 0 := fun i => by simp [he i]
  apply sectorTails_injective
  ext x
  have bounded := sectorArc_error_le_dist hp hq herr (hc x (univ.min' univ_nonempty))
  rw [sectorArc_contrast hp hq, sectorTails_min, map_sub] at bounded
  simpa [sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_eq_zero] using bounded

omit [LinearOrder α] in
private theorem disjoint_of_direction {d : α → ℝ}
    (hd : ∑ x, d x = 0) (hne : d ≠ 0) :
    ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧ (∀ x, p x = 0 ∨ q x = 0) ∧
      ∃ c : ℝ, p - q = c • d := by
  let u (x : α) := max (d x) 0
  let v (x : α) := max (-d x) 0
  have diff (x : α) : u x - v x = d x := by
    dsimp [u, v]
    rcases le_total 0 (d x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  let c := ∑ x, u x
  have vc : (∑ x, v x) = c := by
    have h : (∑ x, (u x - v x)) = 0 := by simp only [diff, hd]
    rw [sum_sub_distrib] at h
    exact (sub_eq_zero.mp h).symm
  have pos : 0 < c := by
    by_contra! h
    have uz : ∑ x, u x = 0 :=
      le_antisymm h (sum_nonneg fun _ _ => le_max_right _ _)
    have vz := vc.trans uz
    apply hne
    funext x
    have h₁ := (sum_eq_zero_iff_of_nonneg (fun y _ => show 0 ≤ u y from le_max_right _ _)).mp
      uz x (mem_univ _)
    have h₂ := (sum_eq_zero_iff_of_nonneg (fun y _ => show 0 ≤ v y from le_max_right _ _)).mp
      vz x (mem_univ _)
    rw [← diff, h₁, h₂, sub_zero, Pi.zero_apply]
  refine ⟨fun x => u x / c, fun x => v x / c,
    ⟨fun _ => div_nonneg (le_max_right _ _) pos.le, ?_⟩,
    ⟨fun _ => div_nonneg (le_max_right _ _) pos.le, ?_⟩, ?_, c⁻¹, ?_⟩
  · rw [← sum_div]; exact div_self pos.ne'
  · rw [← sum_div, vc]; exact div_self pos.ne'
  · intro x
    rcases le_total (d x) 0 with h | h
    · left; simp [u, max_eq_right h]
    · right; simp [v, max_eq_right (neg_nonpos.mpr h)]
  · ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, ← mul_sub, diff]

omit [LinearOrder α] [Fintype α] in
theorem sectorGraph_reachable (a b : ι → α) (i : ι) :
    (sectorGraph a b).Reachable (a i) (b i) := by
  by_cases h : a i = b i
  · rw [h]
  · exact Adj.reachable (G := sectorGraph a b) ⟨h, Or.inl ⟨i, rfl, rfl⟩⟩

private theorem invisible_direction [Nonempty α] (hc : ¬ (sectorGraph a b).Connected) :
    ∃ d : α → ℝ, (∑ x, d x) = 0 ∧ d ≠ 0 ∧
      ∀ i, sectorTails d (a i) = sectorTails d (b i) := by
  classical
  let u := Classical.arbitrary α
  obtain ⟨v, huv⟩ : ∃ v, ¬ (sectorGraph a b).Reachable u v := by
    by_contra! h
    apply hc
    rw [connected_iff_exists_forall_reachable]
    exact ⟨u, h⟩
  let f (x : α) : ℝ := if (sectorGraph a b).Reachable u x then 1 else 0
  obtain ⟨d, hd, step⟩ := sectorArc_of_potential f
  refine ⟨d, hd, ?_, ?_⟩
  · intro hz
    have h := step u v
    simp [hz, f, huv] at h
  · intro i
    have h := sectorGraph_reachable a b i
    have hh : (sectorGraph a b).Reachable u (a i) ↔ (sectorGraph a b).Reachable u (b i) :=
      ⟨fun t => t.trans h, fun t => t.trans h.symm⟩
    apply sub_eq_zero.mp
    rw [step]
    simp only [f, hh, sub_self]

theorem disjoint_of_disconnected [Nonempty α] (hc : ¬ (sectorGraph a b).Connected) :
    ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧ (∀ x, p x = 0 ∨ q x = 0) ∧
      (∀ i, eventMass p (sectorArc (a i) (b i)) = eventMass q (sectorArc (a i) (b i))) := by
  obtain ⟨d, hd, hn, hinv⟩ := invisible_direction hc
  obtain ⟨p, q, hp, hq, hdisj, c, he⟩ := disjoint_of_direction hd hn
  refine ⟨p, q, hp, hq, hdisj, fun i => sub_eq_zero.mp ?_⟩
  rw [sectorArc_contrast hp hq, he, map_smul]
  simp only [Pi.smul_apply, hinv, sub_self]

theorem arcsIdentify_iff_connected [Nonempty α] (a b : ι → α) :
    ArcsIdentify a b ↔ (sectorGraph a b).Connected := by
  refine ⟨?_, arcsIdentify_of_connected⟩
  intro hid
  by_contra hc
  obtain ⟨p, q, hp, hq, hd, he⟩ := disjoint_of_disconnected hc
  have h := hid p q hp hq he
  subst q
  obtain ⟨x, hx⟩ := hp.exists_pos
  exact hx.ne' (or_self_iff.mp (hd x))

theorem sectorGraphCriterion [Nonempty α] (a b : ι → α) :
    SectorGraphCriterion a b :=
  ⟨arcsIdentify_iff_connected a b, disjoint_of_disconnected⟩

omit [LinearOrder α] in
private theorem perturb_positive (hp : IsProbVec p) (hpos : IsFullSupport p)
    {d : α → ℝ} (hd : ∑ x, d x = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      IsProbVec (p + ε • d) ∧ IsFullSupport (p + ε • d) := by
  have := hp.nonempty
  let radius x := p x / (|d x| + 1)
  obtain ⟨z, _, hz⟩ := univ.exists_min_image radius univ_nonempty
  refine ⟨radius z, div_pos (hpos z) (by positivity), ?_⟩
  intro ε hε hlt
  have hpos' : IsFullSupport (p + ε • d) := by
    intro x
    have h := (lt_div_iff₀ (by positivity : 0 < |d x| + 1)).mp (hlt.trans_le (hz x (mem_univ _)))
    change 0 < p x + ε * d x
    nlinarith [neg_le_abs (d x)]
  refine ⟨⟨fun x => (hpos' x).le, ?_⟩, hpos'⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hp.sum_eq_one, hd, mul_zero, add_zero]

/-- Every interior law admits a distinct interior law with the same reports
whenever the endpoint graph is disconnected. -/
theorem interior_ambiguity_of_disconnected (hc : ¬ (sectorGraph a b).Connected)
    (hp : IsProbVec p) (hpos : IsFullSupport p) :
    ∃ q : α → ℝ, IsProbVec q ∧ IsFullSupport q ∧ q ≠ p ∧
      ∀ i, eventMass q (sectorArc (a i) (b i)) = eventMass p (sectorArc (a i) (b i)) := by
  have := hp.nonempty
  obtain ⟨d, hd, hn, hinv⟩ := invisible_direction hc
  obtain ⟨η, hη, small⟩ := perturb_positive hp hpos hd
  obtain ⟨ε, hε, hlt⟩ := exists_between hη
  obtain ⟨hq, hposq⟩ := small ε hε hlt
  refine ⟨_, hq, hposq, ?_, fun i => sub_eq_zero.mp ?_⟩
  · simp [hε.ne', hn]
  · rw [sectorArc_contrast hq hp, add_sub_cancel_left, map_smul]
    simp only [Pi.smul_apply, hinv, sub_self]

/-- The distance-to-target potential is feasible after a sufficiently small
perturbation of any interior sector law. -/
theorem sectorArc_dist_attained (hc : (sectorGraph a b).Connected)
    (hp : IsProbVec p) (hpos : IsFullSupport p) (u v : α) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ q : α → ℝ, IsProbVec q ∧ IsFullSupport q ∧ ArcErrorLE a b q p ε ∧
        |eventMass q (sectorArc u v) - eventMass p (sectorArc u v)| =
          (sectorGraph a b).dist u v * ε := by
  have := hp.nonempty
  let G := sectorGraph a b
  let f (x : α) : ℝ := G.dist x v
  obtain ⟨d, hd, step⟩ := sectorArc_of_potential f
  obtain ⟨η, hη, small⟩ := perturb_positive hp hpos hd
  refine ⟨η, hη, ?_⟩
  intro ε hε hlt
  obtain ⟨hq, hposq⟩ := small ε hε hlt
  have difference (x y : α) :
      |eventMass (p + ε • d) (sectorArc x y) - eventMass p (sectorArc x y)| =
        ε * |f x - f y| := by
    rw [sectorArc_contrast hq hp, add_sub_cancel_left, map_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, step, abs_mul, abs_of_pos hε]
  refine ⟨_, hq, hposq, ?_, ?_⟩
  · intro i
    rw [difference]
    have bound : |f (a i) - f (b i)| ≤ 1 := by
      by_cases h : a i = b i
      · simp [h]
      have hadj : G.Adj (a i) (b i) := ⟨h, Or.inl ⟨i, rfl, rfl⟩⟩
      have h₁ := hc.dist_triangle (u := a i) (v := b i) (w := v)
      have h₂ := hc.dist_triangle (u := b i) (v := a i) (w := v)
      rw [dist_eq_one_iff_adj.mpr hadj] at h₁
      rw [dist_eq_one_iff_adj.mpr hadj.symm] at h₂
      have h₁' : f (a i) ≤ 1 + f (b i) := by dsimp [f, G]; exact_mod_cast h₁
      have h₂' : f (b i) ≤ 1 + f (a i) := by dsimp [f, G]; exact_mod_cast h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_of_le_one_right hε.le bound
  · rw [difference]
    simp [f, G, mul_comm]

theorem sharpSectorDistance (a b : ι → α) : SharpSectorDistance a b := by
  intro hc u v
  have := hc.nonempty
  refine ⟨fun _ _ _ hp hq he => sectorArc_error_le_dist hp hq he (hc u v), ?_⟩
  let p := fun _ : α => 1 / (Fintype.card α : ℝ)
  have hp : IsProbVec p := isProbVec_uniform
  have hpos : IsFullSupport p := fun _ => by dsimp [p]; positivity
  obtain ⟨η, hη, h⟩ := sectorArc_dist_attained hc hp hpos u v
  refine ⟨η, hη, fun ε hε hlt => ?_⟩
  obtain ⟨q, hq, hposq, he, heq⟩ := h ε hε hlt
  exact ⟨q, p, hq, hp, hposq, hpos, he, heq⟩

end

end PlanarMenus.Architecture.Readout
