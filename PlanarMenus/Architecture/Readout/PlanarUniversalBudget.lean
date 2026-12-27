module

public import PlanarMenus.Architecture.Readout.PlanarPairCover
import Mathlib.Tactic

/-! # Minimum number of questions fixed before seeing the geometry

Ask every pair and an optimal connected covering by triples. The
universal characterization and the connected-covering count give
the matching lower bound.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset

/-- Exact minimum size of a universal list consisting of pairs and
triples, including the case of two alternatives. -/
theorem universalPlanarBudget {n : ℕ} (hn : 2 ≤ n) : UniversalPlanarBudget n := by
  refine ⟨fun _ => universalPlanarBudget_lower hn, ?_⟩
  obtain ⟨D, hd, hc, hD⟩ :=
    (menuPairCoverBudget (Fin n) (by rwa [Fintype.card_fin])).2
  let B := (univ : Finset (Fin n)).powersetCard 2
  have hb : ∀ M ∈ B, M.card = 2 := fun _ hm => (mem_powersetCard.mp hm).2
  have hs : ∀ M ∈ B ∪ D, M.card = 2 ∨ M.card = 3 := by
    intro M h
    exact (mem_union.mp h).imp (hb M) (hd M)
  have hp : AllPairMenus (B ∪ D) := by
    intro i j hij
    exact mem_union_left _ (mem_powersetCard.mpr ⟨subset_univ _, by simp [hij]⟩)
  have he : menuTriples (B ∪ D) = menuTriples D := by
    ext M
    simp only [menuTriples, mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, hm⟩
      · have := hb M h
        omega
      · exact ⟨h, hm⟩
    · exact fun h => ⟨Or.inr h.1, h.2⟩
  have hgraph : menuPairGraph (B ∪ D) = menuPairGraph D := by
    unfold menuPairGraph
    rw [he]
  have hu := (universalPlanarCriterion hn hs).mpr ⟨hp, hgraph.symm ▸ hc⟩
  refine ⟨B ∪ D, hs, hu, le_antisymm ?_ (universalPlanarBudget_lower hn hs hu)⟩
  rw [Fintype.card_fin] at hD
  have hB : B.card = n.choose 2 := by simp [B]
  exact (card_union_le B D).trans_eq (congrArg₂ Nat.add hB hD)

end PlanarMenus.Architecture.Readout
