module

public import PlanarMenus.Architecture.Readout.PlanarSmallGraphStatement
public import PlanarMenus.Architecture.Readout.PlanarParabolaStatement

/-! # A four-point design attaining both distance bounds -/

@[expose] public section

namespace PlanarMenus.Architecture.Readout.Examples

/-- The comparison starts
for the third-to-fourth and second-to-first directed segments are
consecutive but three graph steps apart. The latter and the reverse
of the first are four steps apart. -/
def FourRowDistances (F : Fin 4 → ℝ × ℝ) : Prop :=
  let root : RankingPair (Fin 4) := ⟨(3, 2), by decide⟩
  let a := planarRay F root root
  let b := planarRay F root ⟨(0, 1), by decide⟩
  let c := planarRay F root ⟨(2, 3), by decide⟩
  let G := planarSmallGraph F root
  sectorNext a = b ∧ G.dist a b = 3 ∧ G.dist b c = 4

/-- The two distance bounds are attained together on the parabola at
abscissae 1, 2, 4 and 8. -/
def PlanarSmallSharpness : Prop := FourRowDistances (dyadicParabola 4)

end PlanarMenus.Architecture.Readout.Examples
