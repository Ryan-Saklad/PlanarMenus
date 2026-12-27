module

public import PlanarMenus.Architecture.Readout.PlanarPerturbationStatement
public import PlanarMenus.Architecture.Readout.PlanarParabola
import PlanarMenus.Foundations.Probability.CouplingSet
import PlanarMenus.Foundations.Probability.PushEvent
import Mathlib.Tactic

/-! # Preserving every strict order under one generic perturbation

Add a scalar multiple of a fixed configuration with no parallel chords.
A determinant of any two distinct unoriented chords is quadratic in the
scalar, with nonzero leading coefficient. At each of finitely many strict
representatives all comparisons are locally constant in that scalar.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Filter Topology PlanarMenus.Foundations.Probability

noncomputable section

variable {n : ℕ} (F : Fin n → ℝ × ℝ) (root : RankingPair (Fin n))

private theorem quadratic_eventually_ne_zero (a b c : ℝ) (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t*(b + t*c) ≠ 0 := by
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  by_cases ha : a = 0
  · simp only [ha, zero_add]
    by_cases hb : b = 0
    · filter_upwards [ht] with t h
      rw [hb, zero_add]
      exact mul_ne_zero h.ne' (mul_ne_zero h.ne' hc)
    · have he : ContinuousAt (fun t => b + t*c) (0 : ℝ) := by fun_prop
      have h := he.eventually_ne (y := 0) (by simpa using hb)
      filter_upwards [ht, h.filter_mono nhdsWithin_le_nhds] with t h₁ h₂
      exact mul_ne_zero h₁.ne' h₂
  · have he : ContinuousAt (fun t => a + t*(b + t*c)) (0 : ℝ) := by fun_prop
    exact (he.eventually_ne (y := 0) (by simpa using ha)).filter_mono nhdsWithin_le_nhds

private def perturbedRows (G : Fin n → ℝ × ℝ) (t : ℝ) (i : Fin n) : ℝ × ℝ :=
  ((F i).1 + t*(G i).1, (F i).2 + t*(G i).2)

private theorem noParallel_eventually {G : Fin n → ℝ × ℝ} (hp : NoParallelChords G) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), NoParallelChords (perturbedRows F G t) := by
  unfold NoParallelChords
  refine eventually_all.mpr fun e => eventually_all.mpr fun f => ?_
  by_cases he : e = f ∨ e.val = (f.val.2, f.val.1)
  · exact Eventually.of_forall (fun _ _ => he)
  have hne : planarSlope G e f ≠ 0 := fun h => he (hp e f h)
  let b := (rankingDelta F e).1 * (rankingDelta G f).2 +
    (rankingDelta G e).1 * (rankingDelta F f).2 -
    (rankingDelta F e).2 * (rankingDelta G f).1 -
    (rankingDelta G e).2 * (rankingDelta F f).1
  filter_upwards [quadratic_eventually_ne_zero (planarSlope F e f) b _ hne] with t ht
  intro h
  exfalso
  apply ht
  convert h using 1
  dsimp [b, perturbedRows, planarSlope, rankingDelta]
  ring

private theorem strict_eventually (G : Fin n → ℝ × ℝ)
    (w : PlanarSector F root → ℝ × ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x i j, planarScore F (w x) i < planarScore F (w x) j →
      planarScore (perturbedRows F G t) (w x) i < planarScore (perturbedRows F G t) (w x) j := by
  refine eventually_all.mpr fun x => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => ?_
  by_cases h : planarScore F (w x) i < planarScore F (w x) j
  · have hc (k : Fin n) :
        ContinuousAt (fun t => planarScore (perturbedRows F G t) (w x) k) (0 : ℝ) := by
      unfold planarScore perturbedRows
      fun_prop
    have he := (hc i).eventually_lt (hc j) (by simpa [planarScore, perturbedRows] using h)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
    exact fun _ => ht
  · exact Eventually.of_forall fun _ h' => False.elim (h h')

/-- A single generic configuration supports every strict ranking of
the original configuration, even when many pairs are parallel. -/
theorem planarRankingExtension (hf : Function.Injective F) :
    PlanarRankingExtension F root := by
  choose w hw hw' using planarSector_realized F root hf
  obtain ⟨t, hgen, hstrict⟩ := ((noParallel_eventually F (dyadicParabola_noParallel n)).and
    (strict_eventually F root (dyadicParabola n) w)).exists
  let G := perturbedRows F (dyadicParabola n) t
  have hs (x : PlanarSector F root) : Function.Injective (planarScore G (w x)) := by
    intro i j he
    by_contra h
    rcases lt_or_gt_of_ne ((hw x).ne h) with h' | h'
    · exact (hstrict x i j h').ne he
    · exact (hstrict x j i h').ne he.symm
  have hi : Function.Injective G := by
    intro i j hij
    apply hs (planarRay F root root)
    simp only [planarScore, hij]
  choose g hg using fun x => planarSector_of_strict G root hi (w x) (hs x)
  have hem (x : PlanarSector F root) (e : RankingPair (Fin n)) :
      x ∈ rayHalf (planarRay F root e) ↔ g x ∈ rayHalf (planarRay G root e) := by
    rw [← hw' x e, ← hg x e]
    constructor
    · exact hstrict x e.1.2 e.1.1
    · intro h
      rcases lt_or_gt_of_ne ((hw x).ne e.2) with h' | h'
      · exact False.elim (lt_asymm (hstrict x _ _ h') h)
      · exact h'
  refine ⟨G, hi, hgen, g, ?_, hem⟩
  intro x y he
  apply rayHalf_separates
  intro r
  obtain ⟨e, rfl⟩ := planarRay_surjective F root hf r
  rw [hem, hem y, he]

/-- A comparison-preserving injection transports the law without changing
any menu report. Equality of the image laws then recovers the original. -/
theorem IdentifyingPlanarMenus.of_embedding {G : Fin n → ℝ × ℝ}
    {D : Finset (Finset (Fin n))} (hd : IdentifyingPlanarMenus G root D)
    (g : PlanarSector F root → PlanarSector G root) (hi : Function.Injective g)
    (he : ∀ x e, x ∈ rayHalf (planarRay F root e) ↔ g x ∈ rayHalf (planarRay G root e)) :
    IdentifyingPlanarMenus F root D := by
  intro p q hp hq hpq
  have hw (S : Set (Fin n)) (i : Fin n) :
      g ⁻¹' planarSectorWins G root S i = planarSectorWins F root S i := by
    ext x
    simp only [planarSectorWins, Set.mem_preimage, Set.mem_ofPred_eq, ← he]
  have heq : pushMass g p = pushMass g q := by
    apply hd _ _ (isProbVec_pushMass g hp) (isProbVec_pushMass g hq)
    funext i k
    simp only [planarWholeAnswers, eventMass_pushMass, hw]
    exact congrFun (congrFun hpq i) k
  funext x
  simpa [pushMass, hi.eq_iff] using congrFun heq (g x)

/-- A generic design works on the special configuration whose rankings
it contains, without any change to the menu list or cost. -/
theorem planarMenuTransfer (hf : Function.Injective F) : PlanarMenuTransfer F root := by
  intro h
  obtain ⟨G, hi, hp, g, hg, he⟩ := planarRankingExtension F root hf
  obtain ⟨D, hD, hs, hd⟩ := h G hi hp
  exact ⟨D, hD, hs, hd.of_embedding F root g hg he⟩

end

end PlanarMenus.Architecture.Readout
