module

public import PlanarMenus.Architecture.Readout.PlanarUniversalBudgetStatement
public import PlanarMenus.Architecture.Readout.PlanarUniversal
import PlanarMenus.Architecture.Readout.PlanarWholeMenuBudget
import Mathlib.Tactic

/-! # Lower bound for universal menu designs

Chappelon, Knauer, Montejano and Ramírez Alfonsín, *Connected Covering
Numbers*, Theorem 3.2. In the graph on pairs, each triangle can join
at most three components. Applying the clique bound gives the classical
lower bound on the number of triangles.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset

variable {I : Type*} [DecidableEq I] [Fintype I]

theorem menuPairBlock_card (S : Finset I) : (menuPairBlock S).card = S.card.choose 2 := by
  have h : (menuPairBlock S).image Subtype.val = S.powersetCard 2 := by
    ext p
    rw [mem_image, mem_powersetCard]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(mem_filter.mp hq).2, q.property⟩
    · rintro ⟨hp, he⟩
      exact ⟨⟨p, he⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective, h, card_powersetCard]

theorem menuPair_card (I : Type*) [DecidableEq I] [Fintype I] :
    Fintype.card (MenuPair I) = (Fintype.card I).choose 2 := by
  have h : menuPairBlock (univ : Finset I) = univ := by
    ext p
    simp [menuPairBlock]
  simpa only [h, card_univ] using menuPairBlock_card (univ : Finset I)

/-- A connected covering needs at least half the pair count, rounded down. -/
theorem menuPairCover_lower {D : Finset (Finset I)} (hc : (menuPairGraph D).Connected) :
    (Fintype.card I).choose 2 / 2 ≤ (menuTriples D).card := by
  have h := sectorCliqueGraph_card (S := fun M : ↥(menuTriples D) => menuPairBlock M.val) hc
  have two (M : ↥(menuTriples D)) : (menuPairBlock M.val).card - 1 = 2 := by
    rw [menuPairBlock_card, (mem_filter.mp M.property).2]
    decide
  simp only [menuPair_card, two, sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at h
  omega

/-- The binary menus cost a further question per pair. -/
theorem universalPlanarBudget_lower {n : ℕ} (hn : 2 ≤ n) {D : Finset (Finset (Fin n))}
    (hs : ∀ M ∈ D, M.card = 2 ∨ M.card = 3) (hu : UniversalPlanarMenus D) :
    universalMenuCost n ≤ D.card := by
  obtain ⟨hp, hc⟩ := (universalPlanarCriterion hn hs).mp hu
  have htr := menuPairCover_lower hc
  rw [Fintype.card_fin] at htr
  have eq : D.filter (fun M => ¬ M.card = 3) = univ.powersetCard 2 := by
    ext M
    rw [mem_filter, mem_powersetCard]
    constructor
    · exact fun h => ⟨subset_univ _, (hs M h.1).resolve_right h.2⟩
    · rintro ⟨_, h⟩
      refine ⟨?_, by omega⟩
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
      exact hp i j hij
  have h := card_filter_add_card_filter_not (s := D) (fun M => M.card = 3)
  rw [eq, card_powersetCard, card_univ, Fintype.card_fin] at h
  unfold menuTriples at htr
  unfold universalMenuCost
  omega

end PlanarMenus.Architecture.Readout
