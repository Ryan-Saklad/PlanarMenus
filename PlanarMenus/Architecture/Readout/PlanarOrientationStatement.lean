module

public import PlanarMenus.Architecture.Readout.PlanarConvexMenuStatement

/-! # Ordered triples for recursive menu design -/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

variable {I : Type*} (F : I → ℝ × ℝ)

/-- Viewed from x, the three positive turns make one complete circuit. -/
def RadialTriangle (x a b c : I) : Prop :=
  0 < planarTurn F x a b ∧ 0 < planarTurn F x b c ∧ 0 < planarTurn F x c a

/-- A numbering of the selected vertices in strictly convex order. -/
def PlanarCyclicLabelling (S : Finset I) : Prop :=
  ∃ e : Fin S.card ≃ S, ∀ i j k, i < j → j < k →
    0 < planarTurn F (e i) (e j) (e k)

/-- A set either has a strict convex order or contains a point surrounded
by three others. -/
def PlanarOrderOrTriangle (S : Finset I) : Prop :=
  PlanarCyclicLabelling F S ∨
    ∃ x ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, RadialTriangle F x a b c

/-- At most one positive turn per selected point suffices to include
every point as both the start and the finish of some selected turn. -/
def RadialMenuCover (x : I) (S : Finset I) : Prop :=
  ∃ T : Finset (I × I), T.card ≤ S.card ∧
    (∀ e ∈ T, e.1 ∈ S ∧ e.2 ∈ S ∧ 0 < planarTurn F x e.1 e.2) ∧
    (∀ i ∈ S, ∃ j, (i, j) ∈ T) ∧ (∀ i ∈ S, ∃ j, (j, i) ∈ T)

end PlanarMenus.Architecture.Readout
