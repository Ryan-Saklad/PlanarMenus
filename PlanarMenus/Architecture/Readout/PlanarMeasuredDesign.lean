module

public import PlanarMenus.Architecture.Readout.PlanarMeasuredDesignStatement
public import PlanarMenus.Architecture.Readout.PlanarSectorLaw
public import PlanarMenus.Architecture.Readout.PlanarMenuUpper

/-! # Whole-menu identification for arbitrary laws on measurable states -/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

universe u

variable {n : ℕ} {F : Fin n → ℝ × ℝ}

theorem IdentifyingPlanarMenus.measured {root : RankingPair (Fin n)}
    (hf : Function.Injective F) {D : Finset (Finset (Fin n))}
    (hd : IdentifyingPlanarMenus F root D) : IdentifiesMeasuredRankings.{u} F D := by
  intro Ω _ w hw P Q _ _ hp hq he
  have bridge := planarSectorLawBridge F root w hf hw
  apply (samePlanarRankings_iff F root w hf hw P Q hp hq).mpr
  apply hd _ _ (bridge P hp).1 (bridge Q hq).1
  funext i k
  exact ((bridge P hp).2 i.val k).symm.trans
    ((he i.val i.2 k).trans ((bridge Q hq).2 i.val k))

/-- The same fixed small-menu design works for every measurable population
in which ranking ties have probability zero. -/
theorem measuredPlanarMenuUpper [NeZero n] (hn : 2 ≤ n) (hf : Function.Injective F) :
    MeasuredPlanarMenuUpper.{u} F := by
  let root : RankingPair (Fin n) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  obtain ⟨D, hD, hm, hd⟩ := planarMenuUpper hn F root hf
  exact ⟨D, hD, hm, hd.measured hf⟩

end PlanarMenus.Architecture.Readout
