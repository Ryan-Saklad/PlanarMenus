module

public import PlanarMenus.Architecture.Readout.PlanarArc
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Selecting reports by a spanning tree -/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open SimpleGraph Finset PlanarMenus.Foundations.Probability

variable {ι α : Type*} {a b : ι → α}

/-- Every edge of a subgraph has an observed report as a representative.
Loops are immaterial and opposite orientations may represent the same edge. -/
private theorem report_of_edge {T : SimpleGraph α} (hT : T ≤ sectorGraph a b)
    (e : Sym2 α) (he : e ∈ T.edgeSet) : ∃ i, s(a i, b i) = e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have adj : (sectorGraph a b).Adj x y := hT (show T.Adj x y from he)
    rcases adj.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact ⟨i, rfl⟩
    · exact ⟨i, Sym2.eq_swap⟩

variable [Fintype α]

/-- Select one report for each edge of a spanning tree. The original
family need not itself be finite. -/
theorem sectorGraph_spanning_design (hc : (sectorGraph a b).Connected) :
    ∃ s : Finset ι, s.card + 1 = Fintype.card α ∧
      (sectorGraph (fun i : s => a i) (fun i : s => b i)).Connected := by
  classical
  obtain ⟨T, hT, tree⟩ := hc.exists_isTree_le
  have representative (e : T.edgeSet) : ∃ i, s(a i, b i) = e.val :=
    report_of_edge hT _ e.property
  choose g hg using representative
  have inj : Function.Injective g := by
    intro e f h
    apply Subtype.ext
    rw [← hg e, ← hg f, h]
  let : Fintype T.edgeSet := Fintype.ofFinite _
  let s := univ.image g
  refine ⟨s, ?_, tree.connected.mono ?_⟩
  · rw [show s.card = Fintype.card T.edgeSet from
      (card_image_of_injective _ inj).trans card_univ, ← edgeFinset_card]
    exact tree.card_edgeFinset
  · intro x y hxy
    let e : T.edgeSet := ⟨s(x, y), hxy⟩
    have hi : g e ∈ s := mem_image_of_mem _ (mem_univ e)
    refine ⟨hxy.ne, ?_⟩
    rcases Sym2.eq_iff.mp (show s(a (g e), b (g e)) = s(x, y) from hg e) with h | h
    · exact Or.inl ⟨⟨g e, hi⟩, h⟩
    · exact Or.inr ⟨⟨g e, hi⟩, h⟩

variable [LinearOrder α] [Fintype ι]

theorem minimalSectorDesign (a b : ι → α) [Nonempty α] : MinimalSectorDesign a b := by
  intro hid
  obtain ⟨s, hs, hsc⟩ :=
    sectorGraph_spanning_design ((arcsIdentify_iff_connected a b).mp hid)
  refine ⟨?_, s, hs, arcsIdentify_of_connected hsc⟩
  rw [← hs]
  exact Nat.add_le_add_right (card_le_univ _) _

end PlanarMenus.Architecture.Readout
