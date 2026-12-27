module

public import PlanarMenus.Architecture.Readout.PlanarConvexMenuStatement

/-! # An explicit sequence of worst-case planar configurations -/

@[expose] public section

namespace PlanarMenus.Architecture.Readout

/-- Points on the parabola with distinct dyadic abscissae. -/
noncomputable def dyadicParabola (n : ℕ) (i : Fin n) : ℝ × ℝ :=
  ((2 : ℝ) ^ i.val, ((2 : ℝ) ^ i.val)^2)

/-- The dyadic parabola is in strict convex position and its unordered
chords have distinct slopes, for every positive number of alternatives. -/
def DyadicParabolaGeneric (n : ℕ) [NeZero n] : Prop :=
  Function.Injective (dyadicParabola n) ∧ NoParallelChords (dyadicParabola n) ∧
    CyclicConvexPoints (dyadicParabola n)

end PlanarMenus.Architecture.Readout
