module

public import PlanarMenus.Architecture.Readout.PlanarParabolaStatement
public import PlanarMenus.Architecture.Readout.PlanarConvexMenu
import Mathlib.Tactic

/-! # Explicit convex configurations with every chord direction distinct

On the parabola a chord slope is the sum of the two abscissae. The
larger exponent of a sum of two distinct powers of two is determined
by the sum, and subtraction then recovers the other exponent.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open scoped Fin.CommRing

variable {n : ℕ}

/-- In the positive order on a finite cyclic list, each triple traverses
its three distinct positions in one of the three possible cyclic shifts. -/
theorem cyclic_three_cases {i j k : Fin n}
    (h : 0 < (j-i).val) (h' : (j-i).val < (k-i).val) :
    (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) := by
  rcases le_or_gt i j with hij | hji <;> rcases le_or_gt i k with hik | hki
  · rw [Fin.sub_val_of_le hij, Fin.sub_val_of_le hik] at h'
    rw [Fin.sub_val_of_le hij] at h
    omega
  · rw [Fin.sub_val_of_le hij] at h
    omega
  · rw [Fin.coe_sub_iff_lt.mpr hji, Fin.sub_val_of_le hik] at h'
    omega
  · rw [Fin.coe_sub_iff_lt.mpr hji, Fin.coe_sub_iff_lt.mpr hki] at h'
    omega

private theorem dyadic_sum_lt {a b c d : ℕ} (hab : a < b) (hbd : b < d) :
    (2 : ℝ)^a + 2^b < 2^c + 2^d := by
  have h₁ : (2 : ℝ)^a < 2^b := pow_lt_pow_right₀ (by norm_num) hab
  have h₂ : (2 : ℝ)^(b+1) ≤ 2^d := pow_le_pow_right₀ (by norm_num) hbd
  have h₃ : 0 < (2 : ℝ)^c := by positivity
  rw [pow_succ] at h₂
  linarith only [h₁, h₂, h₃]

private theorem dyadic_sorted_unique {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : (2 : ℝ)^a.val + 2^b.val = 2^c.val + 2^d.val) : a = c ∧ b = d := by
  have hbd : b = d := by
    rcases lt_trichotomy b d with hlt | he | hgt
    · exact False.elim ((dyadic_sum_lt (c := c.val) hab hlt).ne h)
    · exact he
    · exact False.elim ((dyadic_sum_lt (c := a.val) hcd hgt).ne h.symm)
  subst d
  exact ⟨Fin.ext ((pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
    (add_right_cancel h)), rfl⟩

private theorem dyadic_unique {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (h : (2 : ℝ)^a.val + 2^b.val = 2^c.val + 2^d.val) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hcd with h₂ | h₂
  · exact .inl (dyadic_sorted_unique h₁ h₂ h)
  · rw [add_comm _ ((2 : ℝ)^d.val)] at h
    exact .inr (dyadic_sorted_unique h₁ h₂ h)
  · rw [add_comm ((2 : ℝ)^a.val)] at h
    exact .inr (dyadic_sorted_unique h₁ h₂ h).symm
  · rw [add_comm ((2 : ℝ)^a.val), add_comm _ ((2 : ℝ)^d.val)] at h
    exact .inl (dyadic_sorted_unique h₁ h₂ h).symm

theorem dyadicParabola_injective (n : ℕ) : Function.Injective (dyadicParabola n) := by
  intro i j h
  exact Fin.ext ((pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
    (congrArg Prod.fst h))

theorem dyadicParabola_noParallel (n : ℕ) : NoParallelChords (dyadicParabola n) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
  change a ≠ b at hab
  change c ≠ d at hcd
  have hinj := (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  have hn₁ : (2 : ℝ)^a.val - 2^b.val ≠ 0 :=
    sub_ne_zero.mpr (hinj.ne (Fin.val_ne_of_ne hab))
  have hn₂ : (2 : ℝ)^c.val - 2^d.val ≠ 0 :=
    sub_ne_zero.mpr (hinj.ne (Fin.val_ne_of_ne hcd))
  have he : ((2 : ℝ)^a.val - 2^b.val) * (2^c.val - 2^d.val) *
      ((2^a.val + 2^b.val) - (2^c.val + 2^d.val)) = 0 := by
    convert congrArg Neg.neg h using 1
    · dsimp [planarSlope, rankingDelta, dyadicParabola]
      ring
    · simp
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hn₁ hn₂))
  rcases dyadic_unique hab hcd he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl rfl
  · exact .inr rfl

private theorem dyadicParabola_left {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    0 < planarTurn (dyadicParabola n) a b c := by
  have h₁ : (2 : ℝ)^a.val < 2^b.val := pow_lt_pow_right₀ (by norm_num) hab
  have h₂ : (2 : ℝ)^b.val < 2^c.val := pow_lt_pow_right₀ (by norm_num) hbc
  convert mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂))) (sub_pos.mpr h₂) using 1
  dsimp [planarTurn, dyadicParabola]
  ring

theorem dyadicParabolaGeneric (n : ℕ) [NeZero n] : DyadicParabolaGeneric n := by
  refine ⟨dyadicParabola_injective n, dyadicParabola_noParallel n, ?_⟩
  intro i j k hij hjk
  rcases cyclic_three_cases hij hjk with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact dyadicParabola_left ha hb
  · convert dyadicParabola_left ha hb using 1
    unfold planarTurn
    ring
  · convert dyadicParabola_left ha hb using 1
    unfold planarTurn
    ring

/-- This explicit point set witnesses the adaptive lower bound for each n. -/
theorem dyadicPlanarMenuLower [NeZero n] {ι O : Type*} (hn : 2 ≤ n)
    (root : RankingPair (Fin n)) (menu : ι → Finset (Fin n))
    (t : PlanarMenus.Foundations.Sequence.QueryTree ι (Fin n → ℝ) O) :
    ConvexPlanarMenuLower (dyadicParabola n) root menu t := by
  obtain ⟨hf, hp, hc⟩ := dyadicParabolaGeneric n
  exact convexPlanarMenuLower root hn hf hp hc menu t

end PlanarMenus.Architecture.Readout
