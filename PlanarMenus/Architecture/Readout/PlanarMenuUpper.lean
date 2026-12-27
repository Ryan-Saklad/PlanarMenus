module

public import PlanarMenus.Architecture.Readout.PlanarChordDesign
public import PlanarMenus.Architecture.Readout.PlanarWholeMenuDesign
public import PlanarMenus.Architecture.Readout.PlanarRadial
import Mathlib.Tactic

/-! # The convex menu bound holds for all planar configurations

A cyclic labelling admits the polygon design. Otherwise a surrounded
label can be removed, and a radial cover puts it back at a cost of at
most one menu per retained label. A generic perturbation transfers the
bound to arbitrary distinct points.
-/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset SimpleGraph

variable {I J : Type*} {F : I → ℝ × ℝ} {n : ℕ}

theorem LeftMenuEdge.image [DecidableEq I] {M : Finset J} {i j : J}
    {v : J → I} (hv : Function.Injective v) (h : LeftMenuEdge (F ∘ v) M i j) :
    LeftMenuEdge F (M.image v) (v i) (v j) := by
  refine ⟨mem_image_of_mem _ h.1, mem_image_of_mem _ h.2.1, hv.ne h.2.2.1, ?_⟩
  intro k hk hki hkj
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
  exact h.2.2.2 l hl (fun he => hki (congrArg v he)) (fun he => hkj (congrArg v he))

theorem CyclicConvexPoints.leftEdge [NeZero n] {F : Fin n → ℝ × ℝ}
    (hc : CyclicConvexPoints F) {M : Finset (Fin n)} {e : GapRay n} (he : e ∈ gapRays M) :
    LeftMenuEdge F M e.start e.finish :=
  ⟨(mem_gapRays.mp he).1, (mem_gapRays.mp he).2.1, e.finish_ne_start.symm,
    fun _ ht => hc.supporting he ht⟩

/-- The polygon design connects the directed chords in the sense of
constant potentials, independently of any larger point configuration. -/
theorem ConnectsChords.of_cyclic [NeZero n] {F : Fin n → ℝ × ℝ}
    (hc : CyclicConvexPoints F) {D : Finset (Finset (Fin n))}
    {α : Type*} (label : GapRay n ≃ α)
    (hg : (menuSectorGraph label (fun i : D => i.val)).Connected) :
    ConnectsChords F univ D := by
  intro U hu
  let menu (i : D) := i.val
  let G := menuSectorGraph label menu
  let V (e : α) := U (label.symm e).start (label.symm e).finish
  have he (m : Σ i, GapArc (menu i)) :
      V (menuArcStart label menu m) = V (menuArcEnd label menu m) := by
    obtain ⟨i, ⟨⟨a,b⟩, ha, hb, hab⟩⟩ := m
    change a.finish = b.start at hab
    change a ∈ gapRays (menu i) at ha
    change b ∈ gapRays (menu i) at hb
    simp only [V, menuArcStart, menuArcEnd, Equiv.symm_apply_apply]
    have hb' := hc.leftEdge hb
    rw [← hab] at hb' ⊢
    exact hu _ i.property _ _ _ (hc.leftEdge ha) hb'
  have hedges {a b} (h : G.Adj a b) : V a = V b := by
    rcases h.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact he i
    · exact (he i).symm
  have hpath {a b : α} (w : G.Walk a b) : V a = V b := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hedges h).trans ih
  obtain ⟨r⟩ := hg.nonempty
  refine ⟨V r, ?_⟩
  intro i _ j _ hij
  obtain ⟨e, he⟩ := gapRay_comparison_bijective.2 ⟨(j,i), hij.symm⟩
  have hs : e.start = i := congrArg (fun z => z.val.2) he
  have hf : e.finish = j := congrArg (fun z => z.val.1) he
  obtain ⟨w⟩ := hg (label e) r
  simpa only [V, Equiv.symm_apply_apply, hs, hf] using hpath w

theorem cyclicMenuDesign_connects [NeZero n] {F : Fin n → ℝ × ℝ}
    (hn : 2 ≤ n) (hc : CyclicConvexPoints F) :
    ConnectsChords F univ (cyclicMenuDesign n) :=
  ConnectsChords.of_cyclic hc (Equiv.refl _) (cyclicMenuDesign_connected hn _)

theorem PlanarCyclicLabelling.chordDesign {S : Finset I} (h : PlanarCyclicLabelling F S)
    (hs : 2 ≤ S.card) : PlanarChordDesign F S := by
  classical
  have : NeZero S.card := ⟨by omega⟩
  obtain ⟨e, he⟩ := h
  let v (i : Fin S.card) := (e i).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hc : CyclicConvexPoints (F ∘ v) := by
    intro i j k hij hjk
    rcases cyclic_three_cases hij hjk with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact he i j k ha hb
    · rw [planarTurn_cycle]
      exact he j k i ha hb
    · rw [← planarTurn_cycle]
      exact he k i j ha hb
  let D := (cyclicMenuDesign S.card).image (fun M => M.image v)
  refine ⟨D, card_image_le.trans (cyclicMenuDesign_card_le hs), ?_, ?_⟩
  · intro M hM
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
    rw [card_image_of_injective N hv]
    refine ⟨?_, cyclicMenuDesign_sizes hs hN⟩
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact (e j).property
  · intro U hu
    have ht : IsMenuPotential (F ∘ v) (cyclicMenuDesign S.card) (fun i j => U (v i) (v j)) := by
      intro M hM i j k hij hjk
      exact hu (M.image v) (mem_image_of_mem _ hM) _ _ _ (hij.image hv) (hjk.image hv)
    obtain ⟨z, hz⟩ := cyclicMenuDesign_connects hs hc _ ht
    refine ⟨z, ?_⟩
    intro i hi j hj hij
    obtain ⟨a, ha⟩ := e.surjective ⟨i, hi⟩
    obtain ⟨b, hb⟩ := e.surjective ⟨j, hj⟩
    have ha' : v a = i := congrArg Subtype.val ha
    have hb' : v b = j := congrArg Subtype.val hb
    rw [← ha', ← hb'] at hij ⊢
    exact hz a (mem_univ _) b (mem_univ _) (fun h => hij (congrArg v h))

/-- Every configuration without parallel chords has a small connecting
design on every subset of at least two labels. -/
theorem planarChordDesign (hp : NoParallelChords F) (S : Finset I) (hs : 2 ≤ S.card) :
    PlanarChordDesign F S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases planarOrderOrTriangle hp (card_pos.mp (by omega : 0 < S.card)) with
      h | ⟨x, hx, a, ha, b, hb, c, hc, hr⟩
    · exact h.chordDesign hs
    · obtain ⟨hxa, hab, hbx⟩ := planarTurn_ne hr.1
      have hcx := (planarTurn_ne hr.2.1).2.2
      have ha' := mem_erase.mpr ⟨hxa.symm, ha⟩
      have hb' := mem_erase.mpr ⟨hbx, hb⟩
      have hc' := mem_erase.mpr ⟨hcx, hc⟩
      have hsize : 2 ≤ (S.erase x).card := one_lt_card.mpr ⟨a, ha', b, hb', hab⟩
      have hd := ih _ (erase_ssubset hx) hsize
      have ht := radialMenuCover hp (notMem_erase x S) hr ha' hb' hc'
      simpa only [insert_erase hx] using hd.insert hsize (notMem_erase x S) ht

/-- For arbitrary distinct planar features, pairs and triples attain
the worst-case bound witnessed by the dyadic parabola. -/
theorem planarMenuUpper [NeZero n] (hn : 2 ≤ n) (F : Fin n → ℝ × ℝ)
    (root : RankingPair (Fin n)) (hf : Function.Injective F) : PlanarMenuUpper F root := by
  apply planarMenuTransfer F root hf
  intro G hi hp
  obtain ⟨D, hD, hs, hd⟩ := planarChordDesign hp univ (by simpa using hn)
  rw [card_univ, Fintype.card_fin] at hD
  exact ⟨D, hD, fun M hM => (hs M hM).2, hd.identifies root hi⟩

end PlanarMenus.Architecture.Readout
