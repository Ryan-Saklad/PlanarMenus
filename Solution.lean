module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
public import PlanarMenus.Architecture.Readout.Examples.PlanarSmallSharpness
public import PlanarMenus.Architecture.Readout.PlanarAnchor
public import PlanarMenus.Architecture.Readout.PlanarArc
public import PlanarMenus.Architecture.Readout.PlanarArcInformation
public import PlanarMenus.Architecture.Readout.PlanarArcIntervals
public import PlanarMenus.Architecture.Readout.PlanarArcVariation
public import PlanarMenus.Architecture.Readout.PlanarConvexMenu
public import PlanarMenus.Architecture.Readout.PlanarMeasuredDesign
public import PlanarMenus.Architecture.Readout.PlanarParabola
public import PlanarMenus.Architecture.Readout.PlanarSectorLaw
public import PlanarMenus.Architecture.Readout.PlanarSectorRealization
public import PlanarMenus.Architecture.Readout.PlanarSmallGraph
public import PlanarMenus.Architecture.Readout.PlanarSmallPolygon
public import PlanarMenus.Architecture.Readout.PlanarUniversal
public import PlanarMenus.Architecture.Readout.PlanarUniversalBudget
public import PlanarMenus.Architecture.Readout.PlanarWholeMenuBudget
public import PlanarMenus.Architecture.Readout.PlanarWholeMenuDesign
public import PlanarMenus.Architecture.Readout.PlanarWinnerArcs

/-! # Solutions: how many menus determine a ranking distribution?

All definitions match `Challenge.lean` identically. The private bridge connects them to the
standalone `PlanarMenus.Architecture.Readout` development. -/

@[expose] public section

noncomputable section

namespace PlanarMenus.Main

open Finset MeasureTheory SimpleGraph
open scoped Fin.CommRing

universe u v w

/-! ## Shared definitions (matching Challenge.lean) -/

def IsProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1
def eventMass {α : Type*} [Fintype α] (p : α → ℝ) (s : Set α) : ℝ := by
  classical exact ∑ a, if a ∈ s then p a else 0
def totalVariation {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := (∑ a, |p a - q a|) / 2
def StrictWinnerOn {ι : Type*} (S : Set ι) (s : ι → ℝ) (i : ι) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, j ≠ i → s j < s i

inductive QueryTree (Q : Type u) (A : Type v) (O : Type w) : Type (max u v w) where
  | done (out : O)
  | ask (q : Q) (next : A → QueryTree Q A O)
def QueryTree.run {Q : Type u} {A : Type v} {O : Type w} (o : Q → A) : QueryTree Q A O → O
  | .done x => x | .ask q f => (f (o q)).run o
def QueryTree.depth {Q : Type u} {A : Type v} {O : Type w} (o : Q → A) : QueryTree Q A O → ℕ
  | .done _ => 0 | .ask q f => (f (o q)).depth o + 1

def orientedWalkCost {V : Type*} {G : SimpleGraph V} (c : V → V → ℝ) {x y : V} (p : G.Walk x y) : ℝ :=
  (p.darts.map fun d => c d.fst d.snd).sum
def orientedWalkDist {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ) (x y : V) : ℝ :=
  sInf (Set.range (orientedWalkCost c : G.Walk x y → ℝ))

def planarScore {I : Type*} (F : I → ℝ × ℝ) (w : ℝ × ℝ) (i : I) : ℝ := (F i).1 * w.1 + (F i).2 * w.2
abbrev RankingPair (I : Type*) := {e : I × I // e.1 ≠ e.2}
def planarBeats {I Ω : Type*} (F : I → ℝ × ℝ) (w : Ω → ℝ × ℝ) (e : RankingPair I) : Set Ω :=
  {x | planarScore F (w x) e.1.2 < planarScore F (w x) e.1.1}
def sectorGraph {ι α : Type*} (a b : ι → α) : SimpleGraph α :=
  SimpleGraph.fromRel fun x y => ∃ i, a i = x ∧ b i = y
def sectorArc {α : Type*} [LinearOrder α] (a b : α) : Set α :=
  if a ≤ b then Set.Ico a b else Set.Ici a ∪ Set.Iio b
def oppositeRay {α : Type*} (r : Bool ×ₗ α) : Bool ×ₗ α := toLex (!(ofLex r).1, (ofLex r).2)
def rayHalf {α : Type*} [LinearOrder α] (r : Bool ×ₗ α) : Set (Bool ×ₗ α) := sectorArc r (oppositeRay r)
def planarOffset {I : Type*} (F : I → ℝ × ℝ) (r e : RankingPair I) : ℝ :=
  (F r.1.1 - F r.1.2).1 * (F e.1.1 - F e.1.2).1 + (F r.1.1 - F r.1.2).2 * (F e.1.1 - F e.1.2).2
def planarSlope {I : Type*} (F : I → ℝ × ℝ) (r e : RankingPair I) : ℝ :=
  (F r.1.1 - F r.1.2).1 * (F e.1.1 - F e.1.2).2 - (F r.1.1 - F r.1.2).2 * (F e.1.1 - F e.1.2).1
def planarCut {I : Type*} (F : I → ℝ × ℝ) (r e : RankingPair I) : WithBot ℝ :=
  if planarSlope F r e = 0 then ⊥ else ↑(-planarOffset F r e / planarSlope F r e)
abbrev PlanarLine {I : Type*} (F : I → ℝ × ℝ) (r : RankingPair I) := Set.range (planarCut F r)
abbrev PlanarSector {I : Type*} (F : I → ℝ × ℝ) (r : RankingPair I) := Bool ×ₗ PlanarLine F r
def planarRay {I : Type*} (F : I → ℝ × ℝ) (r e : RankingPair I) : PlanarSector F r :=
  toLex (decide (if planarSlope F r e = 0 then planarOffset F r e < 0
    else planarSlope F r e < 0), ⟨planarCut F r e, e, rfl⟩)
def PlanarRepresents {I : Type*} (F : I → ℝ × ℝ) (r : RankingPair I) (x : PlanarSector F r) (w : ℝ × ℝ) : Prop :=
  ∀ e, w ∈ planarBeats F id e ↔ x ∈ rayHalf (planarRay F r e)
def planarSectorWins {I : Type*} (F : I → ℝ × ℝ) (r : RankingPair I) (S : Set I) (i : I) : Set (PlanarSector F r) :=
  {x | i ∈ S ∧ ∀ j ∈ S, ∀ h : j ≠ i, x ∈ rayHalf (planarRay F r ⟨(i, j), h.symm⟩)}
def planarSectorLaw {I Ω : Type*} [MeasurableSpace Ω] (F : I → ℝ × ℝ) (r : RankingPair I)
    (w : Ω → ℝ × ℝ) (P : Measure Ω) (x : PlanarSector F r) : ℝ := P.real {ω | PlanarRepresents F r x (w ω)}
def SamePlanarRankings {I Ω : Type*} [MeasurableSpace Ω] (F : I → ℝ × ℝ) (w : Ω → ℝ × ℝ) (P Q : Measure Ω) : Prop :=
  ∀ b : RankingPair I → Bool,
    P.real {ω | ∀ e, ω ∈ planarBeats F w e ↔ b e = true} = Q.real {ω | ∀ e, ω ∈ planarBeats F w e ↔ b e = true}
def ArcsIdentify {ι α : Type*} [LinearOrder α] [Fintype α] (a b : ι → α) : Prop :=
  ∀ p q : α → ℝ, IsProbVec p → IsProbVec q →
    (∀ i, eventMass p (sectorArc (a i) (b i)) = eventMass q (sectorArc (a i) (b i))) → p = q
def ArcErrorLE {ι α : Type*} [LinearOrder α] [Fintype α] (a b : ι → α) (p q : α → ℝ) (ε : ℝ) : Prop :=
  ∀ i, |eventMass p (sectorArc (a i) (b i)) - eventMass q (sectorArc (a i) (b i))| ≤ ε
def sectorMeasurements {ι α : Type*} [Fintype α] (events : ι → Set α) : (α → ℝ) →ₗ[ℝ] (Option ι → ℝ) where
  toFun p | none => ∑ x, p x | some i => eventMass p (events i)
  map_add' p q := funext fun x => by
    classical cases x with | none => exact Finset.sum_add_distrib | some i =>
      dsimp only [eventMass, Pi.add_apply]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ events i <;> simp [h]
  map_smul' c p := funext fun x => by
    classical cases x with | none => simp [Finset.mul_sum] | some i =>
      simp only [eventMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
      exact Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ events i <;> simp [h]
def SeparatesInterior {α O : Type*} [Fintype α] (obs : (α → ℝ) → O) : Prop :=
  ∀ p q, IsProbVec p → (∀ x, 0 < p x) → IsProbVec q → (∀ x, 0 < q x) → obs p = obs q → p = q
def sectorCliqueGraph {ι α : Type*} (S : ι → Finset α) : SimpleGraph α :=
  SimpleGraph.fromRel fun x y => ∃ i, x ∈ S i ∧ y ∈ S i
abbrev GapRay (n : ℕ) := Fin n × Fin (n - 1)
def minimumWholeMenuCost (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n = 2 then 1 else if n = 3 then 4 else (n * n + 1) / 2
def gapRays {n : ℕ} [NeZero n] (M : Finset (Fin n)) : Finset (GapRay n) := by
  classical exact univ.filter fun e => e.1 ∈ M ∧ e.1 + ((e.2.val + 1 : ℕ) : Fin n) ∈ M ∧
    ∀ t : ℕ, 0 < t → t < e.2.val + 1 → e.1 + (t : Fin n) ∉ M
abbrev GapArc {n : ℕ} [NeZero n] (M : Finset (Fin n)) :=
  {e : GapRay n × GapRay n // e.1 ∈ gapRays M ∧ e.2 ∈ gapRays M ∧ e.1.1 + ((e.1.2.val + 1 : ℕ) : Fin n) = e.2.1}
def menuSectorGraph {ι α : Type*} {n : ℕ} [NeZero n] (label : GapRay n ≃ α) (menu : ι → Finset (Fin n)) : SimpleGraph α :=
  sectorGraph (fun j : Σ i, GapArc (menu i) => label j.2.val.1) (fun j => label j.2.val.2)
def cyclicMenuDesign (n : ℕ) [NeZero n] : Finset (Finset (Fin n)) :=
  univ.image (fun x : Fin n => ({x, x + 1} : Finset (Fin n))) ∪
    univ.image (fun p : Fin n × Fin ((n - 2) / 2) => ({p.1, p.1 + ((p.2.val + 1 : ℕ) : Fin n), p.1 - 1} : Finset (Fin n))) ∪
    (range (if n % 2 = 1 then n / 2 + 1 else 0)).image
      (fun i : ℕ => ({(i : Fin n), (i : Fin n) + ((n / 2 : ℕ) : Fin n), (i : Fin n) - 1} : Finset (Fin n)))
def NoParallelChords {I : Type*} (F : I → ℝ × ℝ) : Prop :=
  ∀ e f, planarSlope F e f = 0 → e = f ∨ e.1 = (f.1.2, f.1.1)
def CyclicConvexPoints {n : ℕ} [NeZero n] (F : Fin n → ℝ × ℝ) : Prop :=
  ∀ a b c, 0 < (b - a).val → (b - a).val < (c - a).val →
    0 < ((F b).1 - (F a).1) * ((F c).2 - (F a).2) - ((F b).2 - (F a).2) * ((F c).1 - (F a).1)
def planarWholeAnswers {ι : Type*} {n : ℕ} (F : Fin n → ℝ × ℝ) (r : RankingPair (Fin n))
    (menu : ι → Finset (Fin n)) (p : PlanarSector F r → ℝ) (i : ι) (k : Fin n) : ℝ :=
  eventMass p (planarSectorWins F r (menu i) k)
def dyadicParabola (n : ℕ) (i : Fin n) : ℝ × ℝ := ((2 : ℝ) ^ i.val, ((2 : ℝ) ^ i.val) ^ 2)
def UniversalPlanarMenus {n : ℕ} (D : Finset (Finset (Fin n))) : Prop :=
  ∀ (F : Fin n → ℝ × ℝ) (r : RankingPair (Fin n)), Function.Injective F →
    ∀ p q, IsProbVec p → IsProbVec q →
      planarWholeAnswers F r (fun i : D => i.val) p = planarWholeAnswers F r (fun i : D => i.val) q → p = q
def menuPairGraph {I : Type*} [Fintype I] [DecidableEq I] (D : Finset (Finset I)) :
    SimpleGraph {p : Finset I // p.card = 2} :=
  sectorCliqueGraph fun M : ↥(D.filter (·.card = 3)) => univ.filter fun p => p.val ⊆ M.val
def sectorNext {α : Type*} [LinearOrder α] [Fintype α] (x : α) : α :=
  (monoEquivOfFin α rfl) (finRotate _ ((monoEquivOfFin α rfl).symm x))
def sectorOscillation {α : Type*} [LinearOrder α] [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, |f x - f (sectorNext x)|) / 2
def sectorPotentials {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α] (G : SimpleGraph α) : Set (α → ℝ) :=
  {f | f (univ.min' univ_nonempty) = 0 ∧ ∀ x y, G.Adj x y → |f x - f y| ≤ 1}
def sectorVariationFactor {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α] (G : SimpleGraph α) : ℝ :=
  sSup (sectorOscillation '' sectorPotentials G)
def planarSmallGraph {I : Type*} (F : I → ℝ × ℝ) (r : RankingPair I) : SimpleGraph (PlanarSector F r) :=
  sectorGraph (ι := {ab : PlanarSector F r × PlanarSector F r // ∃ (S : Finset I) (i : I),
    (S.card = 2 ∨ S.card = 3) ∧ i ∈ S ∧ planarSectorWins F r S i = sectorArc ab.1 ab.2}) (·.1.1) (·.1.2)
def SmallMenuErrorLE {I : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ × ℝ) (r : RankingPair I)
    (p q : PlanarSector F r → ℝ) (ε : ℝ) : Prop :=
  ∀ S : Finset I, S.card = 2 ∨ S.card = 3 → ∀ i ∈ S,
    |eventMass p (planarSectorWins F r S i) - eventMass q (planarSectorWins F r S i)| ≤ ε
def sectorWrap {α : Type*} [LinearOrder α] (x y : α) : ℝ := if x ≤ y then 0 else 1
def sectorIntervalCost {α ι : Type*} [LinearOrder α] [Fintype ι] (a b : ι → α) (lo hi : ι → ℝ) (x y : α) : ℝ := by
  classical exact (univ : Finset (Option (ι ⊕ ι))).inf' univ_nonempty fun
    | none => sectorWrap y x
    | some (.inl i) => if a i = x ∧ b i = y then hi i - sectorWrap x y else sectorWrap y x
    | some (.inr i) => if b i = x ∧ a i = y then sectorWrap y x - lo i else sectorWrap y x
def ArcIntervalsConsistent {α ι : Type*} [LinearOrder α] [Fintype α] [Fintype ι]
    (a b : ι → α) (lo hi : ι → ℝ) : Prop :=
  (∀ i, a i = b i → 0 ∈ Set.Icc (lo i) (hi i)) ∧
    ∀ (x : α) (p : (⊤ : SimpleGraph α).Walk x x), p.length ≤ Fintype.card α →
      0 ≤ orientedWalkCost (sectorIntervalCost a b lo hi) p

/-! ## Bridge to PlanarMenus.Architecture.Readout -/

section Bridge

open PlanarMenus.Architecture.Readout

private def toLibTree {Q : Type u} {A : Type v} {O : Type w} :
    QueryTree Q A O → PlanarMenus.Foundations.Sequence.QueryTree Q A O
  | .done x => .done x
  | .ask q f => .ask q fun a => toLibTree (f a)

private theorem toLibTree_run {Q : Type u} {A : Type v} {O : Type w} (o : Q → A)
    (t : QueryTree Q A O) : (toLibTree t).run o = t.run o := by
  induction t with
  | done => rfl
  | ask q f ih => exact ih (o q)

private theorem toLibTree_depth {Q : Type u} {A : Type v} {O : Type w} (o : Q → A)
    (t : QueryTree Q A O) : (toLibTree t).depth o = t.depth o := by
  induction t with
  | done => rfl
  | ask q f ih =>
    change ((toLibTree (f (o q))).queries o).length + 1 = (f (o q)).depth o + 1
    exact congrArg (· + 1) (ih (o q))

private theorem eventMass_eq_lib {α : Type*} [Fintype α] (p : α → ℝ) (s : Set α) :
    eventMass p s = PlanarMenus.Foundations.Probability.eventMass p s := by
  classical
  unfold eventMass
  rw [PlanarMenus.Foundations.Probability.eventMass_def]

private theorem arcsIdentify_iff_lib {ι α : Type*} [LinearOrder α] [Fintype α] (a b : ι → α) :
    ArcsIdentify a b ↔ PlanarMenus.Architecture.Readout.ArcsIdentify a b := by
  unfold ArcsIdentify PlanarMenus.Architecture.Readout.ArcsIdentify
  simp_rw [eventMass_eq_lib]
  rfl

private theorem arcErrorLE_iff_lib {ι α : Type*} [LinearOrder α] [Fintype α] (a b : ι → α)
    (p q : α → ℝ) (ε : ℝ) :
    ArcErrorLE a b p q ε ↔ PlanarMenus.Architecture.Readout.ArcErrorLE a b p q ε := by
  unfold ArcErrorLE PlanarMenus.Architecture.Readout.ArcErrorLE
  simp_rw [eventMass_eq_lib]
  rfl

private theorem sectorMeasurements_eq_lib {ι α : Type*} [Fintype α] (events : ι → Set α) :
    sectorMeasurements events = PlanarMenus.Architecture.Readout.sectorMeasurements events := by
  ext p i
  cases i with
  | none => rfl
  | some k => exact eventMass_eq_lib p (events k)

private theorem planarWholeAnswers_eq_lib {ι : Type*} {n : ℕ} (F : Fin n → ℝ × ℝ)
    (r : RankingPair (Fin n)) (menu : ι → Finset (Fin n)) (p : PlanarSector F r → ℝ) :
    planarWholeAnswers F r menu p =
      PlanarMenus.Architecture.Readout.planarWholeAnswers F r menu p := by
  funext i k
  exact eventMass_eq_lib p _

private theorem universalPlanarMenus_iff_lib {n : ℕ} (D : Finset (Finset (Fin n))) :
    UniversalPlanarMenus D ↔ PlanarMenus.Architecture.Readout.UniversalPlanarMenus D := by
  unfold UniversalPlanarMenus PlanarMenus.Architecture.Readout.UniversalPlanarMenus
    PlanarMenus.Architecture.Readout.IdentifyingPlanarMenus
  simp_rw [planarWholeAnswers_eq_lib]
  rfl

private theorem smallMenuErrorLE_iff_lib {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → ℝ × ℝ) (r : RankingPair I) (p q : PlanarSector F r → ℝ) (ε : ℝ) :
    SmallMenuErrorLE F r p q ε ↔
      PlanarMenus.Architecture.Readout.SmallMenuErrorLE F r p q ε := by
  unfold SmallMenuErrorLE PlanarMenus.Architecture.Readout.SmallMenuErrorLE
  simp_rw [eventMass_eq_lib]
  rfl

private theorem sectorIntervalCost_eq_lib {α ι : Type*} [LinearOrder α] [Fintype ι]
    (a b : ι → α) (lo hi : ι → ℝ) :
    sectorIntervalCost a b lo hi =
      PlanarMenus.Architecture.Readout.sectorIntervalCost a b lo hi := by
  classical
  funext x y
  unfold sectorIntervalCost PlanarMenus.Architecture.Readout.sectorIntervalCost
  congr 1

private theorem arcIntervalsConsistent_iff_lib {α ι : Type*} [LinearOrder α] [Fintype α]
    [Fintype ι] (a b : ι → α) (lo hi : ι → ℝ) :
    ArcIntervalsConsistent a b lo hi ↔
      PlanarMenus.Architecture.Readout.ArcIntervalsConsistent a b lo hi := by
  unfold ArcIntervalsConsistent PlanarMenus.Architecture.Readout.ArcIntervalsConsistent
  simp_rw [sectorIntervalCost_eq_lib]
  rfl

end Bridge

/-! ## Principal theorem proofs -/

section Proofs

open PlanarMenus.Architecture.Readout

/-- Whole menus upper bound (Theorem 1). -/
theorem whole_menu_upper :
    ∀ {n : ℕ} [NeZero n] (_ : 2 ≤ n) (F : Fin n → ℝ × ℝ), Function.Injective F →
      ∃ D : Finset (Finset (Fin n)), D.card ≤ minimumWholeMenuCost n ∧ (∀ M ∈ D, M.card = 2 ∨ M.card = 3) ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (w : Ω → ℝ × ℝ), Measurable w →
          ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
            (∀ᵐ ω ∂P, Function.Injective (planarScore F (w ω))) →
            (∀ᵐ ω ∂Q, Function.Injective (planarScore F (w ω))) →
            (∀ M ∈ D, ∀ i, P.real {ω | StrictWinnerOn M (planarScore F (w ω)) i} =
              Q.real {ω | StrictWinnerOn M (planarScore F (w ω)) i}) → SamePlanarRankings F w P Q :=
  fun hn _ hf => measuredPlanarMenuUpper.{u} hn hf

/-- Whole menus adaptive lower bound and dyadic parabola witness (Theorem 1). -/
theorem whole_menu_adaptive_lower :
    (∀ {n : ℕ} [NeZero n] {ι O : Type*} (_ : 2 ≤ n) (F : Fin n → ℝ × ℝ) (r : RankingPair (Fin n)),
      Function.Injective F → NoParallelChords F → CyclicConvexPoints F →
      ∀ (menu : ι → Finset (Fin n)) (t : QueryTree ι (Fin n → ℝ) O),
        SeparatesInterior (fun p => t.run (planarWholeAnswers F r menu p)) →
        ∀ p, IsProbVec p → (∀ x, 0 < p x) → minimumWholeMenuCost n ≤ t.depth (planarWholeAnswers F r menu p)) ∧
    (∀ (n : ℕ) [NeZero n], Function.Injective (dyadicParabola n) ∧
      NoParallelChords (dyadicParabola n) ∧ CyclicConvexPoints (dyadicParabola n)) := by
  refine ⟨?_, fun n _ => dyadicParabolaGeneric n⟩
  intro n _ ι O hn F r hf hp hc menu t hsep p hprob hfull
  have hlib := convexPlanarMenuLower r hn hf hp hc menu (toLibTree t)
  have hsep' : PlanarMenus.Architecture.Readout.SeparatesInterior
      (fun q => (toLibTree t).run
        (PlanarMenus.Architecture.Readout.planarWholeAnswers F r menu q)) := by
    intro q₁ q₂ hq₁ hf₁ hq₂ hf₂ heq
    let q₁' : PlanarSector F r → ℝ := q₁
    let q₂' : PlanarSector F r → ℝ := q₂
    apply hsep q₁' q₂' hq₁ hf₁ hq₂ hf₂
    dsimp only at heq ⊢
    rw [toLibTree_run, toLibTree_run] at heq
    rw [planarWholeAnswers_eq_lib F r menu q₁', planarWholeAnswers_eq_lib F r menu q₂']
    exact heq
  have h := hlib hsep' p hprob hfull
  rw [toLibTree_depth, ← planarWholeAnswers_eq_lib] at h
  exact h

/-- Sector representation, arc reduction, and measure realization (Lemma 2). -/
theorem sector_representation :
    ∀ {I : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ × ℝ) (r : RankingPair I), Function.Injective F →
      Fintype.card (PlanarSector F r) = 2 * Fintype.card (PlanarLine F r) ∧
      (∀ e f, planarCut F r e = planarCut F r f ↔ planarSlope F e f = 0) ∧
      (∀ x, Function.Injective (planarScore F x) → ∃! s, PlanarRepresents F r s x) ∧
      (∀ s, ∃ x, Function.Injective (planarScore F x) ∧ PlanarRepresents F r s x) ∧
      (∀ (S : Set I) (i : I), S.Nontrivial → (planarSectorWins F r S i).Nonempty →
        ∃ (j k : I) (hj : j ≠ i) (hk : k ≠ i), j ∈ S ∧ k ∈ S ∧
          planarSectorWins F r S i = planarSectorWins F r {i, j, k} i ∧
          planarSectorWins F r S i = sectorArc (planarRay F r ⟨(i, j), hj.symm⟩)
            (oppositeRay (planarRay F r ⟨(i, k), hk.symm⟩))) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (w : Ω → ℝ × ℝ), Measurable w →
        ∀ (P : Measure Ω) [IsProbabilityMeasure P], (∀ᵐ ω ∂P, Function.Injective (planarScore F (w ω))) →
          IsProbVec (planarSectorLaw F r w P) ∧ ∀ S i,
            P.real {ω | StrictWinnerOn S (planarScore F (w ω)) i} =
              eventMass (planarSectorLaw F r w P) (planarSectorWins F r S i)) ∧
      (∀ p : PlanarSector F r → ℝ, IsProbVec p → ∃ P : Measure (ℝ × ℝ), IsProbabilityMeasure P ∧
        (∀ᵐ x ∂P, Function.Injective (planarScore F x)) ∧ planarSectorLaw F r id P = p) := by
  intro I _ _ F r hf
  obtain ⟨hcut, huniq, hreal⟩ := planarSectorRealization F r hf
  refine ⟨card_planarSector F r, hcut, huniq, hreal, planarWinnerReduction F r, ?_,
    realizesPlanarLaws F r hf⟩
  intro Ω _ w hw P _ hstrict
  obtain ⟨hprob, hwin⟩ := planarSectorLawBridge F r w hf hw P hstrict
  exact ⟨hprob, fun S i => (hwin S i).trans (eventMass_eq_lib _ _).symm⟩

/-- Identification from arbitrary reports, disjoint witnesses, and kernel nullity (Theorem 3). -/
theorem graph_identification_criterion :
    (∀ {I ι : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ × ℝ) (r : RankingPair I), Function.Injective F →
      ∀ (S : ι → Set I) (i : ι → I), (∀ k, (S k).Nontrivial) →
        ∃ a b : ι → PlanarSector F r, (∀ k, planarSectorWins F r (S k) (i k) = sectorArc (a k) (b k)) ∧
          ((∀ (P Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
            (∀ᵐ x ∂P, Function.Injective (planarScore F x)) → (∀ᵐ x ∂Q, Function.Injective (planarScore F x)) →
            (∀ k, P.real {x | StrictWinnerOn (S k) (planarScore F x) (i k)} =
              Q.real {x | StrictWinnerOn (S k) (planarScore F x) (i k)}) →
            SamePlanarRankings F id P Q) ↔ (sectorGraph a b).Connected)) ∧
    (∀ {ι α : Type*} [LinearOrder α] [Fintype α] [Nonempty α] (a b : ι → α),
      (ArcsIdentify a b ↔ (sectorGraph a b).Connected) ∧
      (¬ (sectorGraph a b).Connected → ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧ (∀ x, p x = 0 ∨ q x = 0) ∧
        (∀ i, eventMass p (sectorArc (a i) (b i)) = eventMass q (sectorArc (a i) (b i)))) ∧
      Module.finrank ℝ (sectorMeasurements (fun i => sectorArc (a i) (b i))).ker + 1 =
        Nat.card (sectorGraph a b).ConnectedComponent) := by
  refine ⟨fun F r hf S i hs => planarMeasureGraph F r hf S i hs, ?_⟩
  intro ι α _ _ _ a b
  obtain ⟨hid, hdisj⟩ := sectorGraphCriterion a b
  refine ⟨(arcsIdentify_iff_lib a b).trans hid, fun hnc => ?_, ?_⟩
  · obtain ⟨p, q, hp, hq, hdis, heq⟩ := hdisj hnc
    exact ⟨p, q, hp, hq, hdis, fun i => by rw [eventMass_eq_lib, eventMass_eq_lib]; exact heq i⟩
  · rw [sectorMeasurements_eq_lib]
    exact sectorNullity a b

/-- Exact scalar cost, adaptive lower bound, and anchored diameter-`≤ 9` design (Corollary 4). -/
theorem exact_scalar_cost :
    (∀ {ι α O : Type*} [LinearOrder α] [Fintype α] (a b : ι → α) (t : QueryTree ι ℝ O),
      SeparatesInterior (fun p => t.run fun i => eventMass p (sectorArc (a i) (b i))) →
      ∀ p, IsProbVec p → (∀ x, 0 < p x) →
        Fintype.card α ≤ t.depth (fun i => eventMass p (sectorArc (a i) (b i))) + 1) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ × ℝ) (r : RankingPair I), Function.Injective F →
      let idx := PlanarLine F r ⊕ {L : PlanarLine F r // L ≠ ⟨_, r, rfl⟩}
      Fintype.card idx + 1 = Fintype.card (PlanarSector F r) ∧ ∃ a b : idx → PlanarSector F r,
        (∀ L, ∃ i j, i ≠ j ∧ planarSectorWins F r {i, j} i = sectorArc (a (.inl L)) (b (.inl L))) ∧
        (∀ L, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ r.1.1 ∈ ({i, j, k} : Set I) ∧
          planarSectorWins F r {i, j, k} i = sectorArc (a (.inr L)) (b (.inr L))) ∧
        ArcsIdentify a b ∧ (sectorGraph a b).Connected ∧ ∀ u v, (sectorGraph a b).dist u v ≤ 9) := by
  refine ⟨?_, ?_⟩
  · intro ι α O _ _ a b t hsep p hprob hfull
    have hlib := adaptiveSectorLower a b (toLibTree t)
    have hEq (q : α → ℝ) : PlanarMenus.Architecture.Readout.sectorAnswers a b q =
        fun i => eventMass q (sectorArc (a i) (b i)) :=
      funext fun i => (eventMass_eq_lib q _).symm
    have hsep' : PlanarMenus.Architecture.Readout.SeparatesInterior
        (fun q => (toLibTree t).run (PlanarMenus.Architecture.Readout.sectorAnswers a b q)) := by
      intro q₁ q₂ hq₁ hf₁ hq₂ hf₂ heq
      apply hsep q₁ q₂ hq₁ hf₁ hq₂ hf₂
      dsimp only at heq ⊢
      rwa [toLibTree_run, toLibTree_run, hEq, hEq] at heq
    have h := hlib hsep' p hprob hfull
    rwa [toLibTree_depth, hEq] at h
  · intro I _ _ F r hf
    obtain ⟨hcard, a, b, hbin, htern, hconn, hdiam⟩ := planarAnchorAccuracy F r hf
    exact ⟨hcard, a, b, hbin, htern, (arcsIdentify_iff_lib a b).mpr (arcsIdentify_of_connected hconn),
      hconn, hdiam⟩

/-- Cost of connectivity for weighted cliques on directed polygon rays (Lemma 5). -/
theorem cost_of_connectivity :
    ∀ {n : ℕ} {ι : Type*} [Fintype ι] (_ : 2 ≤ n) (S : ι → Finset (GapRay n)),
      (∀ i, ∑ e ∈ S i, (e.2.val + 1) ≤ n) → (sectorCliqueGraph S).Connected →
      n * n * (n - 1) ≤ 2 * ((n - 1) * Fintype.card ι + 1) ∧ minimumWholeMenuCost n ≤ Fintype.card ι :=
  fun hn S => gapCount hn S

/-- Attaining cyclic pair-and-triangle design on a convex polygon (Lemma 6). -/
theorem convex_pairs_and_triangles :
    ∀ {n : ℕ} [NeZero n] {α : Type*} (_ : 2 ≤ n) (label : GapRay n ≃ α),
      (cyclicMenuDesign n).card = minimumWholeMenuCost n ∧
      (∀ M ∈ cyclicMenuDesign n, M.card = 2 ∨ M.card = 3) ∧
      (menuSectorGraph label (fun i : ↥(cyclicMenuDesign n) => i.val)).Connected :=
  fun hn label => wholeMenuAttainment hn label

/-- Universal lists of pairs and triples and exact minimum size `B + ⌊B / 2⌋` (Theorem 7). -/
theorem universal_small_menus :
    ∀ {n : ℕ} (_ : 2 ≤ n),
      let cost := n.choose 2 + n.choose 2 / 2
      (∀ D : Finset (Finset (Fin n)), (∀ M ∈ D, M.card = 2 ∨ M.card = 3) →
        (UniversalPlanarMenus D ↔ (∀ i j, i ≠ j → ({i, j} : Finset (Fin n)) ∈ D) ∧ (menuPairGraph D).Connected)) ∧
      (∀ D : Finset (Finset (Fin n)), (∀ M ∈ D, M.card = 2 ∨ M.card = 3) → UniversalPlanarMenus D → cost ≤ D.card) ∧
      ∃ D : Finset (Finset (Fin n)), (∀ M ∈ D, M.card = 2 ∨ M.card = 3) ∧ UniversalPlanarMenus D ∧ D.card = cost := by
  intro n hn
  obtain ⟨hlow, D, hDmem, hDuniv, hDcard⟩ := universalPlanarBudget hn
  exact ⟨fun D hD => (universalPlanarMenus_iff_lib D).trans (universalPlanarCriterion hn hD),
    fun D hD hu => hlow D hD ((universalPlanarMenus_iff_lib D).mp hu),
    D, hDmem, (universalPlanarMenus_iff_lib D).mpr hDuniv, hDcard⟩

/-- Sharp shortest-path error bound and interior attainment for one prediction (Theorem 8). -/
theorem sharp_prediction_error :
    ∀ {ι α : Type*} [LinearOrder α] [Fintype α] (a b : ι → α), (sectorGraph a b).Connected → ∀ x y : α,
      (∀ (p q : α → ℝ) (ε : ℝ), IsProbVec p → IsProbVec q → ArcErrorLE a b p q ε →
        |eventMass p (sectorArc x y) - eventMass q (sectorArc x y)| ≤ (sectorGraph a b).dist x y * ε) ∧
      (∀ p : α → ℝ, IsProbVec p → (∀ z, 0 < p z) → ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
        ∃ q : α → ℝ, IsProbVec q ∧ (∀ z, 0 < q z) ∧ ArcErrorLE a b q p ε ∧
          |eventMass q (sectorArc x y) - eventMass p (sectorArc x y)| = (sectorGraph a b).dist x y * ε) := by
  intro ι α _ _ a b hc x y
  refine ⟨fun p q ε hp hq herr => ?_, fun p hp hfull => ?_⟩
  · rw [eventMass_eq_lib, eventMass_eq_lib]
    exact (sharpSectorDistance a b hc x y).1 p q ε hp hq ((arcErrorLE_iff_lib a b p q ε).mp herr)
  · obtain ⟨η, hη, hatt⟩ := sectorArc_dist_attained hc hp hfull x y
    refine ⟨η, hη, fun ε hε hlt => ?_⟩
    obtain ⟨q, hq, hqfull, herr, heq⟩ := hatt ε hε hlt
    exact ⟨q, hq, hqfull, (arcErrorLE_iff_lib a b q p ε).mpr herr,
      by rw [eventMass_eq_lib, eventMass_eq_lib]; exact heq⟩

/-- Exact TV error modulus, pair-and-triple accuracy, convex diameter `4`, and dyadic sharpness (Proposition 9). -/
theorem whole_law_tv_error :
    (∀ {ι α : Type*} [LinearOrder α] [Fintype α] [Nonempty α] (a b : ι → α),
      let G := sectorGraph a b; let C := sectorVariationFactor G
      G.Connected → IsGreatest (sectorOscillation '' sectorPotentials G) C ∧
        (Even (Fintype.card α) → (Fintype.card α : ℝ) / 2 ≤ C) ∧ C ≤ (∑ x, (G.dist x (sectorNext x) : ℝ)) / 2 ∧
        ∀ ε : ℝ, 0 ≤ ε → IsGreatest {v : ℝ | ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧
          ArcErrorLE a b p q ε ∧ totalVariation p q = v} (min 1 (C * ε))) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ × ℝ) (r : RankingPair I), Function.Injective F →
      letI : Nonempty (PlanarSector F r) := ⟨planarRay F r r⟩
      let G := planarSmallGraph F r; let m : ℝ := Fintype.card (PlanarLine F r); let C := sectorVariationFactor G
      G.Connected ∧ (∀ x y, G.dist x y ≤ 4) ∧ (∀ x, G.dist x (sectorNext x) ≤ 3) ∧ m ≤ C ∧ C ≤ 3 * m ∧
        ∀ ε : ℝ, 0 ≤ ε →
          (∀ p q, SmallMenuErrorLE F r p q ε ↔ ∀ S : Set I, S.Nontrivial → ∀ i ∈ S,
            |eventMass p (planarSectorWins F r S i) - eventMass q (planarSectorWins F r S i)| ≤ ε) ∧
          IsGreatest {v : ℝ | ∃ p q : PlanarSector F r → ℝ, IsProbVec p ∧ IsProbVec q ∧
            SmallMenuErrorLE F r p q ε ∧ totalVariation p q = v} (min 1 (C * ε))) ∧
    (∀ {n : ℕ} [NeZero n] (_ : 4 ≤ n) (F : Fin n → ℝ × ℝ) (r : RankingPair (Fin n)),
      Function.Injective F → NoParallelChords F → CyclicConvexPoints F → (planarSmallGraph F r).ediam = 4) ∧
    (let F := dyadicParabola 4; let r : RankingPair (Fin 4) := ⟨(3, 2), by decide⟩
     let a := planarRay F r r; let b := planarRay F r ⟨(0, 1), by decide⟩; let c := planarRay F r ⟨(2, 3), by decide⟩
     sectorNext a = b ∧ (planarSmallGraph F r).dist a b = 3 ∧ (planarSmallGraph F r).dist b c = 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι α _ _ _ a b G C hc
    rcases subsingleton_or_nontrivial α with hsub | hnt
    · let _ : Unique α := uniqueOfSubsingleton (Classical.arbitrary α)
      have hpot : sectorOscillation '' sectorPotentials G = {0} := by
        ext r; constructor
        · rintro ⟨f, _, rfl⟩
          simp [sectorOscillation, Subsingleton.elim (sectorNext default) default]
        · rintro rfl
          refine ⟨fun _ => 0, ⟨rfl, fun _ _ _ => by simp⟩, by simp [sectorOscillation]⟩
      have hC : C = 0 := by change sSup (sectorOscillation '' sectorPotentials G) = 0; rw [hpot]; simp
      refine ⟨by rw [hpot, hC]; exact isGreatest_singleton, fun hev => ?_, ?_, fun ε hε => ?_⟩
      · have h1 : Fintype.card α = 1 := Fintype.card_unique
        rw [h1] at hev; exact absurd hev (by decide)
      · rw [hC]; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) zero_le_two
      · have hmin : min (1 : ℝ) (C * ε) = 0 := by rw [hC, zero_mul, min_eq_right zero_le_one]
        rw [hmin]
        have hset : {v : ℝ | ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧
            ArcErrorLE a b p q ε ∧ totalVariation p q = v} = {0} := by
          ext v; constructor
          · rintro ⟨p, q, hp, hq, _, rfl⟩
            have hpq : p = q := funext fun x => by
              have h1 := hp.2; have h2 := hq.2
              rw [Fintype.sum_unique] at h1 h2
              rw [Subsingleton.elim x default, h1, h2]
            simp [hpq, totalVariation]
          · rintro rfl
            refine ⟨fun _ => 1, fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩,
              ⟨fun _ => zero_le_one, by simp⟩, fun _ => by simp [hε], by simp [totalVariation]⟩
        rw [hset]; exact isGreatest_singleton
    · obtain ⟨h1, h2, h3, h4⟩ := sectorVariationModulus a b hc
      refine ⟨h1, h2, h3, fun ε hε => ?_⟩
      have hset : {v : ℝ | ∃ p q : α → ℝ, IsProbVec p ∧ IsProbVec q ∧
          ArcErrorLE a b p q ε ∧ totalVariation p q = v} =
        {v : ℝ | ∃ p q : α → ℝ, PlanarMenus.Foundations.Probability.IsProbVec p ∧
          PlanarMenus.Foundations.Probability.IsProbVec q ∧
          PlanarMenus.Architecture.Readout.ArcErrorLE a b p q ε ∧
          PlanarMenus.Foundations.Probability.totalVariation p q = v} := by
        ext v; simp_rw [arcErrorLE_iff_lib]; rfl
      rw [hset]; exact h4 ε hε
  · intro I _ _ F r hf
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := planarSmallAccuracy r hf
    refine ⟨h1, h2, h3, h4, h5, fun ε hε => ?_⟩
    obtain ⟨heq, hgr⟩ := h6 ε hε
    refine ⟨fun p q => ?_, ?_⟩
    · rw [smallMenuErrorLE_iff_lib, heq p q]
      unfold PlanarMenus.Architecture.Readout.AllMenuErrorLE
      simp_rw [eventMass_eq_lib]; rfl
    · have hset : {v : ℝ | ∃ p q : PlanarSector F r → ℝ, IsProbVec p ∧ IsProbVec q ∧
          SmallMenuErrorLE F r p q ε ∧ totalVariation p q = v} =
        {v : ℝ | ∃ p q : PlanarMenus.Architecture.Readout.PlanarSector F r → ℝ,
          PlanarMenus.Foundations.Probability.IsProbVec p ∧
          PlanarMenus.Foundations.Probability.IsProbVec q ∧
          PlanarMenus.Architecture.Readout.SmallMenuErrorLE F r p q ε ∧
          PlanarMenus.Foundations.Probability.totalVariation p q = v} := by
        ext v; simp_rw [smallMenuErrorLE_iff_lib]; rfl
      rw [hset]; exact hgr
  · intro n _ hn F r hf hp hc
    exact planarSmall_convex_diameter r hf hp hc hn
  · exact PlanarMenus.Architecture.Readout.Examples.planarSmallSharpness

/-- Difference-constraint feasibility and sharp probability intervals from one table (Corollary 10). -/
theorem sharp_interval_bounds :
    ∀ {I ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι] (F : I → ℝ × ℝ) (r : RankingPair I)
      (S : ι → Set I) (i : ι → I) (lo hi : ι → ℝ), (∀ k, (S k).Nontrivial) →
      let fits := fun p : PlanarSector F r → ℝ => IsProbVec p ∧ ∀ k,
        eventMass p (planarSectorWins F r (S k) (i k)) ∈ Set.Icc (lo k) (hi k)
      ∃ a b : ι → PlanarSector F r, (∀ k, planarSectorWins F r (S k) (i k) = sectorArc (a k) (b k)) ∧
        ((∃ p, fits p) ↔ ArcIntervalsConsistent a b lo hi) ∧
        (ArcIntervalsConsistent a b lo hi → ∀ x y t, (∃ p, fits p ∧ eventMass p (sectorArc x y) = t) ↔
          let D := orientedWalkDist (⊤ : SimpleGraph (PlanarSector F r)) (sectorIntervalCost a b lo hi)
          t ∈ Set.Icc (sectorWrap x y - D y x) (sectorWrap x y + D x y)) := by
  intro I ι _ _ _ F r S i lo hi hS
  obtain ⟨a₀, b₀, harc, hfeas, hrange⟩ := planarIntervalCriterion F r S i lo hi hS
  let a : ι → PlanarSector F r := a₀
  let b : ι → PlanarSector F r := b₀
  have hfits (p : PlanarSector F r → ℝ) :
      (IsProbVec p ∧ ∀ k, eventMass p (planarSectorWins F r (S k) (i k)) ∈ Set.Icc (lo k) (hi k)) ↔
      (PlanarMenus.Foundations.Probability.IsProbVec p ∧ ∀ k,
        PlanarMenus.Foundations.Probability.eventMass p
          (PlanarMenus.Architecture.Readout.planarSectorWins F r (S k) (i k)) ∈ Set.Icc (lo k) (hi k)) := by
    simp_rw [eventMass_eq_lib]; rfl
  refine ⟨a, b, harc, ?_, ?_⟩
  · dsimp only
    rw [arcIntervalsConsistent_iff_lib a b lo hi]
    exact (exists_congr hfits).trans hfeas
  · intro hcons x y t
    dsimp only
    have hr := hrange ((arcIntervalsConsistent_iff_lib a b lo hi).mp hcons) x y t
    rw [sectorIntervalCost_eq_lib a b lo hi]
    refine (exists_congr fun p => and_congr (hfits p) ?_).trans hr
    rw [eventMass_eq_lib]; rfl

end Proofs

end PlanarMenus.Main
