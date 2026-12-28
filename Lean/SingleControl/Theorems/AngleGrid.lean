module
public import SingleControl.SignedRealizationClock
public import SingleControl.Theorems.AnglePhysical
public import SingleControl.Theorems.CalibrationRound

/-! # Choosing one angle and one fine mesh for a compact family -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff

open SingleControl.Cone.Passive
open SingleControl.WavePacket SingleControl.WavePacket.Word

/-- On the centered data, realize the target directly at the given tolerance.
The reserve for the exact primitive correction is part of the conclusion. -/
def DirectGrid : Prop :=
  ∀ {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p}
    {L δ R t u τ : ℝ} {f : Frame L} {B₀ : Inlet.Band p t}
    {U : Set ℝ} {F : Finset (Probe I)}
    {q : Window B₀ U u} {e : Persistent dom B₀ F U} {j : Inlet.Fibre p t} [Live I B₀ j U]
    {ψ : ℝ → ℝ} (tube : Tube f A E δ) (v₀ : Setup f c p I.φ)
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
      fun r => A₀ y t * I.φ r + D y t * copies dom B₀ F j u ψ r) →
    (∀ k y u, JointWall.Reads dom v₀.Y₀ (X k) (drive k) (A₀ y) (G y) u ↔ u = Z (k,y)) →
    ∃ B, JointWall.Realizes dom v₀.Y₀ I.φ X drive A₀ G B η ε

theorem DirectGrid.onGrid (build : DirectGrid) : OnGrid := by
  intro A E Γ dom c p I L δ R t u τ f B₀ U F q e j _ ψ tube v₀ a band z hψ hz hplan
    S η ε hS hη hε K₀ P _ _ _ _ _ _ X drive A₀ D I₀ J₀ hA hD G hg
  have hsub := union_subset hA.inner hD.inner
  rw [sub_self] at hsub
  obtain ⟨a₀,a₁,ha,hb,ht,hj⟩ := Cone.Passive.compact_window hS (hA.compact.union hD.compact) hsub
  obtain ⟨Z,hread⟩ := Calibration.target_family v₀.lift hA hD hj (ha.trans hb).le ht hg dom X drive
  obtain ⟨H,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨w,hw⟩ := grid_preparation
  obtain ⟨hs,O,_,ho⟩ := grid_budget hD
  obtain ⟨m,K,α,b₀,M,N,gain,lo,hi,B,J,plan⟩ := hplan hw (max 1 O)
  obtain ⟨s,h₁,h₂⟩ := exists_between ht
  exact build tube v₀ a band z hψ hz plan l hS hη hε X drive A₀ D G Z hA hD hs
    (le_max_left _ _) (fun y t ht => (ho y t ht).trans (le_max_right _ _))
    ha hb h₁ h₂ hj hg hread

end SingleControl.SignedRealization
