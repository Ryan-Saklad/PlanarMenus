module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

@[expose] public section

/-! # Real difference constraints on an undirected graph

Each available edge can be traversed in either direction, with potentially
different real costs. Nonnegative closed walks are sufficient for feasibility
because a return walk bounds the costs of all outward walks from below. -/

namespace PlanarMenus.Foundations.Sequence

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

noncomputable section

/-- The sum of the directed costs along a graph walk. -/
def orientedWalkCost (cost : V → V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.darts.map fun d => cost d.fst d.snd).sum

@[simp] theorem orientedWalkCost_nil (cost : V → V → ℝ) (u : V) :
    orientedWalkCost cost (Walk.nil : G.Walk u u) = 0 := rfl

@[simp] theorem orientedWalkCost_cons (cost : V → V → ℝ) {u v w : V}
    (adj : G.Adj u v) (p : G.Walk v w) :
    orientedWalkCost cost (Walk.cons adj p) = cost u v + orientedWalkCost cost p := rfl

@[simp] theorem orientedWalkCost_append (cost : V → V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    orientedWalkCost cost (p.append q) = orientedWalkCost cost p + orientedWalkCost cost q := by
  simp [orientedWalkCost, Walk.darts_append]

/-- A discrepancy `D` that vanishes on the diagonal and satisfies the triangle
inequality, read through a map `f` of the vertices, is bounded along every walk
by the walk's cost when each edge's cost bounds the discrepancy across it. -/
theorem le_orientedWalkCost_of_triangle {X : Type*} (D : X → X → ℝ) (f : V → X)
    {cost : V → V → ℝ} (refl : ∀ x, D x x = 0)
    (triangle : ∀ a b c, D a c ≤ D a b + D b c)
    (edge : ∀ x y, G.Adj x y → D (f x) (f y) ≤ cost x y) {u v : V} (p : G.Walk u v) :
    D (f u) (f v) ≤ orientedWalkCost cost p := by
  induction p with
  | nil => simp [refl]
  | @cons u v w adj rest ih =>
    rw [orientedWalkCost_cons]
    exact (triangle (f u) (f v) (f w)).trans (add_le_add (edge u v adj) ih)

/-- A potential respects each directed edge's upper bound on the increase. -/
def IsEdgePotential (G : SimpleGraph V) (cost : V → V → ℝ) (p : V → ℝ) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → p v - p u ≤ cost u v

/-- Each closed walk has nonnegative total cost. -/
def NonnegativeClosedWalks (G : SimpleGraph V) (cost : V → V → ℝ) : Prop :=
  ∀ (u : V) (p : G.Walk u u), 0 ≤ orientedWalkCost cost p

/-- Infimum of weighted walk costs. Its shortest-distance interpretation is
for reachable endpoints with nonnegative closed walks. -/
def orientedWalkDist (G : SimpleGraph V) (cost : V → V → ℝ) (u v : V) : ℝ :=
  sInf (Set.range (orientedWalkCost cost : G.Walk u v → ℝ))

theorem IsEdgePotential.le_walk {cost : V → V → ℝ} {p : V → ℝ}
    (h : IsEdgePotential G cost p) {u v : V} (q : G.Walk u v) :
    p v - p u ≤ orientedWalkCost cost q := by
  induction q with
  | nil => simp
  | cons adj tail ih =>
    rw [orientedWalkCost_cons]
    linarith [h adj]

theorem IsEdgePotential.nonnegativeClosedWalks {cost : V → V → ℝ} {p : V → ℝ}
    (h : IsEdgePotential G cost p) : NonnegativeClosedWalks G cost := by
  intro u q
  simpa using h.le_walk q

private theorem walkCosts_bddBelow {cost : V → V → ℝ} (h : NonnegativeClosedWalks G cost)
    {u v : V} (connected : G.Reachable u v) :
    BddBelow (Set.range (orientedWalkCost cost : G.Walk u v → ℝ)) := by
  obtain ⟨back⟩ := connected.symm
  refine ⟨-orientedWalkCost cost back, ?_⟩
  rintro _ ⟨q, rfl⟩
  have bound := h u (q.append back)
  rw [orientedWalkCost_append] at bound
  linarith

theorem orientedWalkDist_self {cost : V → V → ℝ} (h : NonnegativeClosedWalks G cost) (u : V) :
    orientedWalkDist G cost u u = 0 := by
  apply le_antisymm
  · exact csInf_le (walkCosts_bddBelow h (Reachable.refl u)) ⟨Walk.nil, rfl⟩
  · unfold orientedWalkDist
    exact le_csInf ⟨0, Walk.nil, rfl⟩ (by rintro _ ⟨q, rfl⟩; exact h u q)

theorem orientedWalkDist_le_add_edge {cost : V → V → ℝ} (h : NonnegativeClosedWalks G cost)
    {r u v : V} (reachable : G.Reachable r u) (adj : G.Adj u v) :
    orientedWalkDist G cost r v ≤ orientedWalkDist G cost r u + cost u v := by
  rw [← sub_le_iff_le_add]
  have reachesTarget := reachable.trans adj.reachable
  obtain ⟨path⟩ := reachable
  apply le_csInf (s := Set.range (orientedWalkCost cost : G.Walk r u → ℝ)) ⟨_, path, rfl⟩
  rintro _ ⟨q, rfl⟩
  have bound := csInf_le (walkCosts_bddBelow h reachesTarget)
    (show orientedWalkCost cost (q.append adj.toWalk) ∈
      Set.range (orientedWalkCost cost : G.Walk r v → ℝ) from ⟨_, rfl⟩)
  rw [orientedWalkCost_append] at bound
  simpa [orientedWalkDist, Adj.toWalk] using sub_le_iff_le_add.mpr bound

theorem exists_edgePotential_iff {cost : V → V → ℝ} :
    (∃ p : V → ℝ, IsEdgePotential G cost p) ↔ NonnegativeClosedWalks G cost := by
  constructor
  · rintro ⟨p, hp⟩
    exact hp.nonnegativeClosedWalks
  · intro h
    let root (v : V) := Quot.out (G.connectedComponentMk v)
    have reachable (v : V) : G.Reachable (root v) v :=
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
    refine ⟨fun v => orientedWalkDist G cost (root v) v, ?_⟩
    intro u v adj
    have sameRoot : root u = root v :=
      congrArg Quot.out (SimpleGraph.ConnectedComponent.sound adj.reachable)
    change orientedWalkDist G cost (root v) v - orientedWalkDist G cost (root u) u ≤ cost u v
    rw [← sameRoot]
    exact sub_le_iff_le_add'.mpr (orientedWalkDist_le_add_edge h (reachable u) adj)

theorem IsEdgePotential.le_dist {cost : V → V → ℝ} {p : V → ℝ}
    (h : IsEdgePotential G cost p) {u v : V} (reachable : G.Reachable u v) :
    p v - p u ≤ orientedWalkDist G cost u v := by
  obtain ⟨walk⟩ := reachable
  unfold orientedWalkDist
  exact le_csInf ⟨_, walk, rfl⟩ (by rintro _ ⟨q, rfl⟩; exact h.le_walk q)

private theorem edgePotential_with_root {cost : V → V → ℝ} {base : V → ℝ}
    (h : IsEdgePotential G cost base) (r : V) :
    ∃ p : V → ℝ, IsEdgePotential G cost p ∧
      ∀ v, G.Reachable r v → p v = orientedWalkDist G cost r v := by
  classical
  let p (v : V) := if G.Reachable r v then orientedWalkDist G cost r v else base v
  refine ⟨p, ?_, fun v hv => ite_eq_left hv⟩
  intro u v adj
  have iff : G.Reachable r u ↔ G.Reachable r v :=
    ⟨fun hu => hu.trans adj.reachable, fun hv => hv.trans adj.symm.reachable⟩
  by_cases hu : G.Reachable r u
  · simp only [p, ite_eq_left hu, ite_eq_left (iff.mp hu)]
    exact sub_le_iff_le_add'.mpr (orientedWalkDist_le_add_edge h.nonnegativeClosedWalks hu adj)
  · simp only [p, ite_eq_right hu, ite_eq_right (mt iff.mpr hu)]
    exact h adj

private theorem walkCost_bypass_le_of_pathClosures [DecidableEq V] {cost : V → V → ℝ}
    (h : ∀ ⦃a b : V⦄ (edge : G.Adj a b) (q : G.Walk b a),
      q.IsPath → 0 ≤ orientedWalkCost cost (Walk.cons edge q))
    {u v : V} (p : G.Walk u v) :
    orientedWalkCost cost p.bypass ≤ orientedWalkCost cost p := by
  induction p with
  | nil => exact le_rfl
  | @cons u v w adj tail ih =>
    simp only [Walk.bypass, orientedWalkCost_cons]
    split_ifs with inside
    · have closed := h adj (tail.bypass.takeUntil u inside) (tail.bypass_isPath.takeUntil inside)
      have split := congrArg (orientedWalkCost cost) (tail.bypass.take_spec inside)
      rw [orientedWalkCost_append] at split
      rw [orientedWalkCost_cons] at closed
      linarith
    · rw [orientedWalkCost_cons]
      linarith

/-- Removing repeated vertices cannot increase walk cost when closed walks
have nonnegative costs. -/
theorem orientedWalkCost_bypass_le [DecidableEq V] {cost : V → V → ℝ}
    (h : NonnegativeClosedWalks G cost) {u v : V} (p : G.Walk u v) :
    orientedWalkCost cost p.bypass ≤ orientedWalkCost cost p :=
  walkCost_bypass_le_of_pathClosures (by
    intro a b edge q _
    exact h a (Walk.cons edge q)) p

/-- In a finite graph, closed walks with at most one edge per vertex suffice
for feasibility. In particular, the check includes two traversals of a
single undirected edge in opposite directions. -/
theorem nonnegativeClosedWalks_iff_short [Fintype V] (cost : V → V → ℝ) :
    NonnegativeClosedWalks G cost ↔ ∀ (u : V) (p : G.Walk u u),
      p.length ≤ Fintype.card V → 0 ≤ orientedWalkCost cost p := by
  classical
  constructor
  · intro h u p _
    exact h u p
  · intro h u p
    have lower := walkCost_bypass_le_of_pathClosures (cost := cost) (by
      intro a b edge q path
      exact h a (Walk.cons edge q) (Nat.succ_le_of_lt path.length_lt)) p
    have nil := (Walk.isPath_iff_nil.mp p.bypass_isPath).eq_nil
    simpa only [nil, orientedWalkCost_nil] using lower

/-- A reachable pair in a finite graph has a simple path attaining the
shortest walk bound. -/
theorem exists_path_cost_eq_dist [Fintype V] {cost : V → V → ℝ}
    (h : NonnegativeClosedWalks G cost) {u v : V} (reachable : G.Reachable u v) :
    ∃ p : G.Path u v, orientedWalkCost cost p.1 = orientedWalkDist G cost u v := by
  classical
  have ⟨q⟩ := reachable
  let weight (p : G.Path u v) := orientedWalkCost cost p.1
  obtain ⟨p, _, min⟩ := Set.exists_min_image Set.univ weight Set.finite_univ
    ⟨q.toPath, Set.mem_univ _⟩
  refine ⟨p, le_antisymm ?_ (csInf_le (walkCosts_bddBelow h reachable) ⟨p.1, rfl⟩)⟩
  refine le_csInf (s := Set.range (orientedWalkCost cost : G.Walk u v → ℝ)) ⟨_, q, rfl⟩ ?_
  rintro _ ⟨r, rfl⟩
  exact (min r.toPath (Set.mem_univ _)).trans (orientedWalkCost_bypass_le h r)

/-- The full feasible set of a potential difference. Within a component both
distance bounds are attained, and between components every real value is feasible. -/
theorem edgePotential_sub_iff {cost : V → V → ℝ} {base : V → ℝ}
    (h : IsEdgePotential G cost base) (u v : V) (e : ℝ) :
    (∃ p : V → ℝ, IsEdgePotential G cost p ∧ p v - p u = e) ↔
      (G.Reachable u v → e ∈ Set.Icc (-orientedWalkDist G cost v u)
        (orientedWalkDist G cost u v)) := by
  classical
  constructor
  · rintro ⟨p, hp, rfl⟩ reach
    have backwards := hp.le_dist reach.symm
    exact ⟨by linarith, hp.le_dist reach⟩
  · intro interval
    by_cases reach : G.Reachable u v
    · obtain ⟨p, hp, pp⟩ := edgePotential_with_root h u
      obtain ⟨q, hq, qq⟩ := edgePotential_with_root h v
      let m (x : V) := min (p x) (q x + e)
      have mz : m u = 0 := by
        change min (p u) (q u + e) = 0
        rw [show p u = 0 from (pp u (Reachable.refl _)).trans
          (orientedWalkDist_self h.nonnegativeClosedWalks _), qq u reach.symm]
        exact min_eq_left (by linarith [(interval reach).1])
      have me : m v = e := by
        change min (p v) (q v + e) = e
        rw [show q v = 0 from (qq v (Reachable.refl _)).trans
          (orientedWalkDist_self h.nonnegativeClosedWalks _), pp v reach, zero_add]
        exact min_eq_right (interval reach).2
      refine ⟨m, ?_, by rw [me, mz, sub_zero]⟩
      intro a b edge
      have pbound := hp edge
      have qbound := hq edge
      rcases min_choice (p a) (q a + e) with ha | ha
      · have bound := min_le_left (p b) (q b + e)
        change m b - min (p a) (q a + e) ≤ cost a b
        rw [ha]
        exact (sub_le_sub_right bound _).trans pbound
      · have bound := min_le_right (p b) (q b + e)
        change m b - min (p a) (q a + e) ≤ cost a b
        rw [ha]
        apply (sub_le_sub_right bound _).trans
        linarith
    · let shift (x : V) : ℝ := if G.Reachable u x then base v - base u - e else 0
      refine ⟨fun x => base x + shift x, ?_, ?_⟩
      · intro a b adj
        have iff : G.Reachable u a ↔ G.Reachable u b :=
          ⟨fun ha => ha.trans adj.reachable, fun hb => hb.trans adj.symm.reachable⟩
        have same : shift a = shift b := by simp only [shift, iff]
        simp only [same, add_sub_add_right_eq_sub]
        exact h adj
      · simp only [shift, ite_eq_right reach, ite_eq_left (Reachable.refl u), add_zero]
        ring

/-- With a constant cost `c` on every directed edge, a walk costs `c` per step. -/
theorem orientedWalkCost_const (c : ℝ) {u v : V} (p : G.Walk u v) :
    orientedWalkCost (fun _ _ => c) p = p.length * c := by
  induction p with
  | nil => simp
  | cons adj tail ih =>
    rw [orientedWalkCost_cons, ih, Walk.length_cons]
    push_cast
    ring

/-- With a constant nonnegative cost `c`, the weighted walk distance between reachable
vertices is `c` times the graph distance. -/
theorem orientedWalkDist_const {c : ℝ} (hc : 0 ≤ c) {u v : V} (reachable : G.Reachable u v) :
    orientedWalkDist G (fun _ _ => c) u v = G.dist u v * c := by
  obtain ⟨p, hp⟩ := reachable.exists_walk_length_eq_dist
  unfold orientedWalkDist
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨p, by rw [orientedWalkCost_const, hp]⟩
    rintro _ ⟨q, rfl⟩
    rw [orientedWalkCost_const]
    exact mul_nonneg (Nat.cast_nonneg _) hc
  · refine le_csInf ⟨_, p, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    rw [orientedWalkCost_const]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast SimpleGraph.dist_le q) hc

end
end PlanarMenus.Foundations.Sequence
