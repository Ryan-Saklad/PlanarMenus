module

public import PlanarMenus.Architecture.Readout.PlanarWholeMenuDesignStatement
public import PlanarMenus.Architecture.Readout.PlanarWholeMenuLower

/-! # Attaining the whole-menu lower bound with pairs and triples -/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

open Finset SimpleGraph
open scoped Fin.CommRing

variable {n : ℕ} [NeZero n] {α ι : Type*}

private theorem cyclicMenuDesign_two :
    (cyclicMenuDesign 2).card ≤ minimumWholeMenuCost 2 := by decide

private theorem cyclicMenuDesign_three :
    (cyclicMenuDesign 3).card ≤ minimumWholeMenuCost 3 := by decide

private theorem all_triangles_three :
    ∀ x : Fin 3, gapTriangle x 1 ∈ cyclicMenuDesign 3 := by decide

/-- The actual number of distinct menus is bounded by counting the
specified rotations before removing any coincidences. -/
theorem cyclicMenuDesign_card_le (hn : 2 ≤ n) :
    (cyclicMenuDesign n).card ≤ minimumWholeMenuCost n := by
  by_cases h₂ : n = 2
  · subst n
    exact cyclicMenuDesign_two
  by_cases h₃ : n = 3
  · subst n
    exact cyclicMenuDesign_three
  have hn₄ : 4 ≤ n := by omega
  have estimate : (cyclicMenuDesign n).card ≤
      n + n * ((n - 2) / 2) + (if n % 2 = 1 then n / 2 + 1 else 0) := by
    unfold cyclicMenuDesign
    refine (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
    · exact card_image_le.trans_eq (card_univ.trans (Fintype.card_fin _))
    · exact card_image_le.trans_eq (by simp)
    · exact card_image_le.trans_eq (card_range _)
  refine estimate.trans ?_
  have shrink : n + n * ((n - 2) / 2) = n * (n / 2) := by
    calc
      _ = n * (1 + (n - 2) / 2) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by congr 1; omega
  rw [shrink, minimumWholeMenuCost, ite_eq_right (by omega : ¬ n ≤ 1), ite_eq_right h₂, ite_eq_right h₃]
  split
  · have h : 2 * (n / 2) + 1 = n := by omega
    have hmul := congrArg (fun k => n * k) h
    have hsum : 2 * (n * (n / 2) + (n / 2 + 1)) = n * n + 1 := by nlinarith
    omega
  · have h : 2 * (n / 2) = n := by omega
    have hmul := congrArg (fun k => n * k) h
    have hsum : 2 * (n * (n / 2)) = n * n := by nlinarith
    omega

theorem adjacentMenu_mem_design (i : Fin n) : adjacentMenu i ∈ cyclicMenuDesign n :=
  mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i)))))

theorem gapTriangle_mem_design (i : Fin n) {d : ℕ} (hd : 0 < d)
    (hsmall : d ≤ (n - 2) / 2) : gapTriangle i d ∈ cyclicMenuDesign n := by
  refine mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ?_))))
  exact ⟨(i, ⟨d - 1, by omega⟩), mem_univ _, by simp [Nat.sub_add_cancel hd]⟩

theorem middleGap_mem_design (hodd : n % 2 = 1) {k : ℕ} (hk : k ≤ n / 2) :
    gapTriangle (k : Fin n) (n / 2) ∈ cyclicMenuDesign n := by
  refine mem_union.mpr (Or.inr (mem_image.mpr ⟨k, ?_, rfl⟩))
  rw [mem_range, ite_eq_left hodd]
  exact Nat.lt_succ_of_le hk

theorem cyclicMenuDesign_sizes (hn : 2 ≤ n) {M : Finset (Fin n)} (h : M ∈ cyclicMenuDesign n) :
    M.card = 2 ∨ M.card = 3 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have tri (i : Fin n) (d : ℕ) :
      (gapTriangle i d).card = 2 ∨ (gapTriangle i d).card = 3 := by
    have hne : i - 1 ≠ i := by simp
    have hle : 1 < (gapTriangle i d).card := one_lt_card.mpr
      ⟨i - 1, by simp [gapTriangle], i, by simp [gapTriangle], hne⟩
    have hup : (gapTriangle i d).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans_eq (by simp)) _)
    omega
  simp only [cyclicMenuDesign, mem_union, mem_image] at h
  rcases h with ((⟨i, _, rfl⟩ | ⟨⟨i, d⟩, _, rfl⟩) | ⟨i, _, rfl⟩)
  · left
    exact card_pair_eq_two_iff.mpr (by simp)
  · exact tri _ _
  · exact tri _ _

/-- Consecutive directed edges give a measured winner report. -/
theorem menuSectorGraph_reachable (label : GapRay n ≃ α) (menu : ι → Finset (Fin n))
    (i : ι) {e f : GapRay n} (he : e ∈ gapRays (menu i)) (hf : f ∈ gapRays (menu i))
    (h : e.finish = f.start) :
    (menuSectorGraph label menu).Reachable (label e) (label f) :=
  sectorGraph_reachable (menuArcStart label menu) (menuArcEnd label menu)
    ⟨i, ⟨(e, f), he, hf, h⟩⟩

/-- A triangle edge remains consecutive as long as the third item is
not strictly between its endpoints. Allow the third item to coincide
with the second so this also applies to binary menus. -/
private theorem gapRay_of_three {x y z : Fin n} {d u : ℕ}
    (hd : 0 < d) (hdu : d + u < n) (hy : x + (d : Fin n) = y)
    (hz : y + (u : Fin n) = z) :
    GapRay.ofGap x d hd (by omega) ∈ gapRays {x, y, z} := by
  rw [mem_gapRays]
  simp only [GapRay.start_ofGap, GapRay.finish, GapRay.gap_ofGap, hy, mem_insert,
    mem_singleton, true_or, or_true, true_and]
  intro t ht htd h
  have ht' : t < n := by omega
  have cast (k : ℕ) (hk : k < n) (he : x + (t : Fin n) = x + (k : Fin n)) :
      t = k := by
    have eq := congrArg Fin.val (add_left_cancel he)
    rwa [Fin.val_cast_of_lt ht', Fin.val_cast_of_lt hk] at eq
  rcases h with h | h | h
  · exact ht.ne' (cast 0 (by omega) (by simpa only [Nat.cast_zero, add_zero] using h))
  · exact htd.ne (cast d (by omega) (h.trans hy.symm))
  · have he : x + ((d + u : ℕ) : Fin n) = z := by
      rw [Nat.cast_add, ← add_assoc, hy, hz]
    have := cast _ hdu (h.trans he.symm)
    omega

private abbrev designGraph (label : GapRay n ≃ α) :=
  menuSectorGraph label (fun i : ↥(cyclicMenuDesign n) => i.val)

private def unitRay (hn : 2 ≤ n) (x : Fin n) := GapRay.ofGap x 1 (by decide) hn

private theorem pair_step (hn : 2 ≤ n) (label : GapRay n ≃ α) (x : Fin n) :
    (designGraph label).Reachable (label (unitRay hn x))
      (label (GapRay.ofGap (x + 1) (n - 1) (by omega) (by omega))) := by
  have hback : x + 1 + ((n - 1 : ℕ) : Fin n) = x := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Fin.natCast_self, Nat.cast_one]
    abel
  refine menuSectorGraph_reachable label (fun j : ↥(cyclicMenuDesign n) => j.val)
    ⟨adjacentMenu x, adjacentMenu_mem_design x⟩ ?_ ?_ ?_
  · have h := gapRay_of_three (x := x) (y := x + 1) (z := x + 1) (d := 1) (u := 0)
      (by decide) (by omega) (by simp) (by simp)
    simpa [unitRay, adjacentMenu] using h
  · have h := gapRay_of_three (x := x + 1) (y := x) (z := x) (d := n - 1) (u := 0)
      (by omega) (by omega) hback (by simp)
    simpa [adjacentMenu, pair_comm] using h
  · simp [GapRay.finish, unitRay]

/-- From the unit edge of a selected triangle both other directed
segments are reachable. -/
private theorem triangle_steps (hn : 2 ≤ n) (label : GapRay n ≃ α)
    (x : Fin n) {d u : ℕ} (hd : 0 < d) (hu : 0 < u) (hs : d + u + 1 = n)
    (hM : gapTriangle x d ∈ cyclicMenuDesign n) :
    (designGraph label).Reachable (label (unitRay hn (x - 1)))
      (label (GapRay.ofGap x d hd (by omega))) ∧
    (designGraph label).Reachable (label (unitRay hn (x - 1)))
      (label (GapRay.ofGap (x + (d : Fin n)) u hu (by omega))) := by
  let y := x + (d : Fin n)
  let z := x - 1
  have hy : x + (d : Fin n) = y := rfl
  have hz : y + (u : Fin n) = z := by
    rw [show z = x - 1 from rfl, eq_sub_iff_add_eq]
    change x + (d : Fin n) + (u : Fin n) + 1 = x
    have h : (d : Fin n) + (u : Fin n) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one, Fin.natCast_self] using
        congrArg (fun k : ℕ => (k : Fin n)) hs
    rw [add_assoc x (d : Fin n) (u : Fin n), add_assoc x, h, add_zero]
  have hx : z + ((1 : ℕ) : Fin n) = x := by simp [z]
  have he₁ := gapRay_of_three hd (by omega) hy hz
  have he₂ := gapRay_of_three hu (by omega) hz hx
  have he₃ := gapRay_of_three (by decide : 0 < 1) (by omega) hx hy
  have rotate (a b c : Fin n) : ({a, b, c} : Finset (Fin n)) = {c, a, b} := by
    ext
    simp only [mem_insert, mem_singleton]
    tauto
  rw [rotate y z x] at he₂
  rw [← rotate x y z] at he₃
  let i : ↥(cyclicMenuDesign n) := ⟨_, hM⟩
  refine ⟨menuSectorGraph_reachable label (fun j : ↥(cyclicMenuDesign n) => j.val) i he₃ he₁ ?_,
    (menuSectorGraph_reachable label (fun j : ↥(cyclicMenuDesign n) => j.val) i he₂ he₃ ?_).symm⟩
  · simpa only [unitRay, GapRay.finish, GapRay.start_ofGap, GapRay.gap_ofGap] using hx
  · simpa only [GapRay.finish, GapRay.start_ofGap, GapRay.gap_ofGap] using hz

private theorem consecutive_triangle (hn : 3 ≤ n) (x : Fin n) :
    gapTriangle x 1 ∈ cyclicMenuDesign n := by
  by_cases h₃ : n = 3
  · subst n
    exact all_triangles_three x
  exact gapTriangle_mem_design x (by decide) (by omega)

/-- The selected consecutive triangles connect every unit-gap ray.
For a two-vertex polygon the one pair already does this. -/
private theorem reach_unit (hn : 2 ≤ n) (label : GapRay n ≃ α) (x : Fin n) :
    (designGraph label).Reachable (label (unitRay hn 0)) (label (unitRay hn x)) := by
  have step (y : Fin n) : (designGraph label).Reachable (label (unitRay hn y))
      (label (unitRay hn (y + 1))) := by
    by_cases h₂ : n = 2
    · subst n
      exact pair_step hn label y
    have h := triangle_steps hn label (y + 1) (d := 1) (u := n - 2)
      (by decide) (by omega) (by omega) (consecutive_triangle (by omega) _)
    simpa only [add_sub_cancel_right, unitRay] using h.1
  have walk (k : ℕ) : (designGraph label).Reachable (label (unitRay hn 0))
      (label (unitRay hn (k : Fin n))) := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      rw [Nat.cast_succ]
      exact ih.trans (step _)
  simpa only [Fin.cast_val_eq_self] using walk x.val

/-- Every directed segment is connected to a unit edge. The last case
splits the self-paired gap between starts `i` and `i + n/2`. -/
theorem cyclicMenuDesign_connected (hn : 2 ≤ n) (label : GapRay n ≃ α) :
    (menuSectorGraph label (fun i : ↥(cyclicMenuDesign n) => i.val)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨label (unitRay hn 0), ?_⟩
  intro v
  obtain ⟨e, rfl⟩ := label.surjective v
  let x := e.start
  let d := e.gap
  have hd : 0 < d := e.gap_pos
  have hdn : d < n := e.gap_lt
  have hrep : GapRay.ofGap x d hd hdn = e :=
    GapRay.eq_of_start_gap rfl (GapRay.gap_ofGap x d hd hdn)
  rw [← hrep]
  by_cases hmax : d = n - 1
  · have h := (reach_unit hn label (x - 1)).trans (pair_step hn label (x - 1))
    simpa only [hmax, sub_add_cancel] using h
  let u := n - 1 - d
  have hu : 0 < u := by dsimp [u]; omega
  have hs : d + u + 1 = n := by dsimp [u]; omega
  by_cases hsmall : d ≤ (n - 2) / 2
  · exact (reach_unit hn label (x - 1)).trans (triangle_steps hn label x hd hu hs
      (gapTriangle_mem_design x hd hsmall)).1
  by_cases hsmall' : u ≤ (n - 2) / 2
  · let y := x - (u : Fin n)
    have h := (reach_unit hn label (y - 1)).trans (triangle_steps hn label y hu hd
      (by omega) (gapTriangle_mem_design y hu hsmall')).2
    simpa only [y, sub_add_cancel] using h
  have hodd : n % 2 = 1 := by omega
  have hd' : d = n / 2 := by omega
  have hu' : u = n / 2 := by omega
  by_cases hx : x.val ≤ n / 2
  · have hM : gapTriangle x d ∈ cyclicMenuDesign n := by
      simpa only [hd', Fin.cast_val_eq_self] using middleGap_mem_design hodd hx
    exact (reach_unit hn label (x - 1)).trans (triangle_steps hn label x hd hu hs hM).1
  let k := x.val - n / 2
  have hk : k ≤ n / 2 := by
    have := x.isLt
    dsimp [k]
    omega
  have hxy : (k : Fin n) + (u : Fin n) = x := by
    have hku : k + u = x.val := by dsimp [k]; omega
    rw [← Nat.cast_add, hku, Fin.cast_val_eq_self]
  have hM : gapTriangle (k : Fin n) u ∈ cyclicMenuDesign n := by
    simpa only [hu'] using middleGap_mem_design hodd hk
  have h := (reach_unit hn label ((k : Fin n) - 1)).trans
    (triangle_steps hn label (k : Fin n) hu hd (by omega) hM).2
  simpa only [hxy] using h

theorem wholeMenuAttainment (hn : 2 ≤ n) (label : GapRay n ≃ α) :
    WholeMenuAttainment label := by
  have hc := cyclicMenuDesign_connected hn label
  have hl := wholeMenuLower hn label (fun i : ↥(cyclicMenuDesign n) => i.val) hc
  rw [Fintype.card_coe] at hl
  exact ⟨le_antisymm (cyclicMenuDesign_card_le hn) hl, fun _ h => cyclicMenuDesign_sizes hn h, hc⟩

open PlanarMenus.Foundations.Sequence PlanarMenus.Foundations.Probability

/-- A single fixed list of optimal length works for all sector laws,
including boundary laws with zeros. -/
theorem fixedWholeMenuUpper [LinearOrder α] [Fintype α] (hn : 2 ≤ n)
    (label : GapRay n ≃ α) (score : α → Fin n → ℝ)
    (cert : HasCyclicWinnerArcs label (fun i : ↥(cyclicMenuDesign n) => i.val) score) :
    ∃ qs : List (Finset (Fin n)), qs.length = minimumWholeMenuCost n ∧
      (∀ M ∈ qs, M.card = 2 ∨ M.card = 3) ∧
      ∀ p q : α → ℝ, IsProbVec p → IsProbVec q →
        (QueryTree.askList qs).run (wholeMenuShares score id p) =
          (QueryTree.askList qs).run (wholeMenuShares score id q) → p = q := by
  classical
  obtain ⟨hsize, hmenus, hc⟩ := wholeMenuAttainment hn label
  refine ⟨(cyclicMenuDesign n).toList, by simpa using hsize,
    fun M hM => hmenus M (mem_toList.mp hM), fun p q hp hq he => ?_⟩
  rw [QueryTree.run_askList, QueryTree.run_askList, List.map_inj_left] at he
  exact cert.identifies hc hp hq (funext fun i => he i.val (mem_toList.mpr i.property))

end PlanarMenus.Architecture.Readout
