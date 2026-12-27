module

public import PlanarMenus.Architecture.Readout.PlanarWholeMenuBudget
public import PlanarMenus.Architecture.Readout.PlanarWholeMenuGaps
public import PlanarMenus.Architecture.Readout.PlanarArcInformation
public import PlanarMenus.Foundations.Choice.Winners

/-! # A lower bound for whole menus of arbitrary size

The only geometric input is the correspondence of oriented rays to
boundary labels. A connected graph of measured winner arcs yields a
connected family of cliques on consecutive menu edges. The weight of
such a clique is at most the number of alternatives.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open SimpleGraph Finset PlanarMenus.Foundations.Probability
open PlanarMenus.Foundations.Sequence PlanarMenus.Foundations.Choice

variable {ι α : Type*} {n : ℕ} [NeZero n]

theorem gapRays_connected {label : GapRay n ≃ α} {menu : ι → Finset (Fin n)}
    (hc : (menuSectorGraph label menu).Connected) :
    (sectorCliqueGraph (fun i => gapRays (menu i))).Connected := by
  let proj : menuSectorGraph label menu →g sectorCliqueGraph (fun i => gapRays (menu i)) :=
    { toFun := label.symm
      map_rel' := by
        intro x y h
        refine sectorCliqueGraph_adj.mpr ⟨label.symm.injective.ne h.ne, ?_⟩
        rcases h.2 with ⟨⟨i, e⟩, rfl, rfl⟩ | ⟨⟨i, e⟩, rfl, rfl⟩
        · exact ⟨i, by simpa only [menuArcStart, Equiv.symm_apply_apply] using e.property.1,
            by simpa only [menuArcEnd, Equiv.symm_apply_apply] using e.property.2.1⟩
        · exact ⟨i, by simpa only [menuArcEnd, Equiv.symm_apply_apply] using e.property.2.1,
            by simpa only [menuArcStart, Equiv.symm_apply_apply] using e.property.1⟩ }
  exact hc.map proj label.symm.surjective

theorem wholeMenuLower [Fintype ι] (hn : 2 ≤ n) (label : GapRay n ≃ α)
    (menu : ι → Finset (Fin n)) : WholeMenuLower label menu := by
  intro hc
  exact (gapCount hn (fun i => gapRays (menu i))
    (fun i => forward_gaps_le (menu i)) (gapRays_connected hc)).2

variable [LinearOrder α] [Fintype α] {A O : Type*}

theorem adaptiveWholeMenuLower (hn : 2 ≤ n) (label : GapRay n ≃ α)
    (menu : ι → Finset (Fin n)) (answer : (α → ℝ) → ι → A) (t : QueryTree ι A O) :
    AdaptiveWholeMenuLower label menu answer t := by
  classical
  intro ha hsep p hp hpos
  let group (j : Σ i, GapArc (menu i)) := j.1
  have hc := connected_of_interior_transcript (menuArcStart label menu) (menuArcEnd label menu)
    group answer (fun p q i hp hq agree =>
      ha p q i hp hq fun e => agree ⟨i, e⟩ rfl) t hsep hp hpos
  let s := t.distinctQueries (answer p)
  have hs : (menuSectorGraph label (fun i : s => menu i)).Connected := by
    apply hc.mono
    intro x y h
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨⟨⟨i, e⟩, hi⟩, rfl, rfl⟩ | ⟨⟨⟨i, e⟩, hi⟩, rfl, rfl⟩
    · exact Or.inl ⟨⟨⟨i, List.mem_toFinset.mpr hi⟩, e⟩, rfl, rfl⟩
    · exact Or.inr ⟨⟨⟨i, List.mem_toFinset.mpr hi⟩, e⟩, rfl, rfl⟩
  have h := wholeMenuLower hn label (fun i : s => menu i) hs
  rw [Fintype.card_coe] at h
  exact h.trans (t.card_distinctQueries_le_depth (answer p))

/-- The full vector of strict winner probabilities, with zero in
coordinates absent from the queried menu. -/
noncomputable def wholeMenuShares (score : α → Fin n → ℝ) (menu : ι → Finset (Fin n))
    (p : α → ℝ) (i : ι) (k : Fin n) : ℝ :=
  eventMass p {x | StrictWinnerOn (menu i) (score x) k}

/-- The strict winner at a vertex is observed on the arc between its
incoming and outgoing directed edges. -/
def HasCyclicWinnerArcs (label : GapRay n ≃ α) (menu : ι → Finset (Fin n))
    (score : α → Fin n → ℝ) : Prop :=
  ∀ i (e : GapArc (menu i)), {x | StrictWinnerOn (menu i) (score x) e.val.1.finish} =
    sectorArc (label e.val.1) (label e.val.2)

/-- All coordinates of the winner vector are determined by the arcs,
including the known answers for empty menus and singletons. -/
theorem HasCyclicWinnerArcs.determined {label : GapRay n ≃ α} {menu : ι → Finset (Fin n)}
    {score : α → Fin n → ℝ} (h : HasCyclicWinnerArcs label menu score) :
    DeterminedByMenuShares label menu (wholeMenuShares score menu) := by
  intro p q i hp hq he
  funext k
  unfold wholeMenuShares
  by_cases hk : k ∈ menu i
  · by_cases hcard : 2 ≤ (menu i).card
    · obtain ⟨e, heq⟩ := exists_gapArc_of_mem hcard hk
      rw [← heq, h i e]
      exact he e
    · have heq : {x | StrictWinnerOn (menu i) (score x) k} = Set.univ := by
        refine Set.eq_univ_of_forall fun _ => ⟨hk, fun j hj hjk => ?_⟩
        exact (hcard (Finset.one_lt_card.mpr ⟨j, hj, k, hk, hjk⟩)).elim
      rw [heq, eventMass_univ, eventMass_univ, hp.sum_eq_one, hq.sum_eq_one]
  · have heq : {x | StrictWinnerOn (menu i) (score x) k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx => hk hx.1
    rw [heq, eventMass_empty, eventMass_empty]

/-- A connected design recovers the law from the full winner vectors. -/
theorem HasCyclicWinnerArcs.identifies {label : GapRay n ≃ α} {menu : ι → Finset (Fin n)}
    {score : α → Fin n → ℝ} (h : HasCyclicWinnerArcs label menu score)
    (hc : (menuSectorGraph label menu).Connected)
    {p q : α → ℝ} (hp : IsProbVec p) (hq : IsProbVec q)
    (he : wholeMenuShares score menu p = wholeMenuShares score menu q) : p = q := by
  refine arcsIdentify_of_connected (a := menuArcStart label menu)
    (b := menuArcEnd label menu) hc p q hp hq ?_
  rintro ⟨i, e⟩
  have hs := congrFun (congrFun he i) e.val.1.finish
  simpa only [wholeMenuShares, h i e, menuArcStart, menuArcEnd] using hs

/-- Connectivity is also necessary when every coordinate of every
queried winner vector is available. -/
theorem HasCyclicWinnerArcs.identifies_iff [Nonempty α] {label : GapRay n ≃ α}
    {menu : ι → Finset (Fin n)} {score : α → Fin n → ℝ}
    (h : HasCyclicWinnerArcs label menu score) :
    (∀ p q, IsProbVec p → IsProbVec q →
      wholeMenuShares score menu p = wholeMenuShares score menu q → p = q) ↔
      (menuSectorGraph label menu).Connected := by
  constructor
  · intro hsep
    apply (arcsIdentify_iff_connected (menuArcStart label menu) (menuArcEnd label menu)).mp
    intro p q hp hq he
    exact hsep p q hp hq (funext fun i => h.determined p q i hp hq (fun e => he ⟨i, e⟩))
  · exact fun hc _ _ hp hq => h.identifies hc hp hq

end PlanarMenus.Architecture.Readout
