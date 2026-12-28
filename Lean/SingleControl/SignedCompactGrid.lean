module
public import SingleControl.SignedGridBudget
public import SingleControl.CalibrationAvailable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Compact-data specialization of the two limiting steps -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U I : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}


/-- The physical limit test on centered data. All slots lie before
the common final free interval. -/
def CompactGrid : Prop :=
  ∀ {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c}
    {L δ R t u τ : ℝ} {f : Frame L} {B₀ : Inlet.Band p t}
    {I U : Set ℝ} {F : Finset (Probe I)}
    {q : Window B₀ U u} {e : Persistent dom B₀ F U} {j : Inlet.Fibre p t}
    {ψ : ℝ → ℝ} (tube : Tube f A E δ) (v₀ : Setup f c p p.u)
    (a : Aligned f c v₀.θ) (band : Band f (interior A) E δ R)
    (z : Cone.Rough.BoundaryData c),
    Inlet.Trace c (copies dom B₀ F j u ψ) →
    ⇑z =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ →
    ∀ {b : ℝ → ℝ} {prep : Calibration.Preparation b}
      {m : Cut.OutwardLift p v₀.Y₀} {K : Set ℝ} {α : ℝ} {b₀ : ↥F → ℝ}
      {M N gain lo hi B J O : ℝ},
    GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O →
    ∀ {S η ε H : ℝ} (_l : VelocityInterpolation (interior A) H),
    0 < S → 0 < η → 0 < ε →
    ∀ {K₀ P : Type} [TopologicalSpace K₀] [CompactSpace K₀] [T2Space K₀]
      [TopologicalSpace P] [CompactSpace P] [T2Space P]
      (X : C(K₀,Solenoidal (interior A))) (drive : C(K₀,Reset.Drive (interior A) S))
      (A₀ D : P → ℝ → ℝ) (G : C(P,Signals c S)) (Z : C(K₀ × P,Scalar (interior A)))
      {I₀ J₀ : Set ℝ} {a₀ a₁ s : ℝ},
    Cone.Background S S I₀ A₀ → Cone.Background S S J₀ D →
    Continuous (fun x : P × ℝ => D x.1 x.2) → 1 ≤ O →
    (∀ y, ∀ t ∈ Icc 0 S, |D y t| ≤ O) →
    0 < a₀ → a₀ < a₁ → a₁ < s → s < S →
    I₀ ∪ J₀ ⊆ Ioo a₀ a₁ →
    (∀ y, ∀ᵐ t ∂time S, ⇑(G y t) =ᵐ[Cone.Inlet.ds c]
      fun r => A₀ y t * p.u r + D y t * copies dom B₀ F j u ψ r) →
    (∀ k y u, JointWall.Reads dom v₀.Y₀ (X k) (drive k) (A₀ y) (G y) u ↔ u = Z (k,y)) →
    Calibration.TwoLimits dom v₀.Y₀ p.u X drive A₀ D G Z a₀ a₁ η ε

theorem CompactGrid.onGrid (build : CompactGrid) : OnGrid := by
  intro A E Γ dom c p L δ R t u τ f B₀ I U F q e j ψ tube v₀ a band z hψ hz hplan
  apply Calibration.availability v₀.lift
  intro S η ε hS hη hε K₀ P _ _ _ _ _ _ X drive A₀ D G Z I₀ J₀ a₀ a₁ hA hD ha hb ht hj hg hread
  obtain ⟨H,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨w,hw⟩ := grid_preparation
  obtain ⟨hs,O,_,ho⟩ := grid_budget hD
  obtain ⟨m,K,α,b₀,M,N,gain,lo,hi,B,J,plan⟩ := hplan hw (max 1 O)
  obtain ⟨s,h₁,h₂⟩ := exists_between ht
  exact build tube v₀ a band z hψ hz plan l hS hη hε X drive A₀ D G Z hA hD hs
    (le_max_left _ _) (fun y t ht => (ho y t ht).trans (le_max_right _ _))
    ha hb h₁ h₂ hj hg hread

theorem CompactGrid.boundary (build : CompactGrid) : SingleControl.Wall.BoundaryStatement :=
  OnGrid.boundary (CompactGrid.onGrid build)

end SingleControl.Signed
