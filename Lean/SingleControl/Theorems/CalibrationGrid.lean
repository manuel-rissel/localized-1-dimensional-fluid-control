module
public import SingleControl.Theorems.CalibrationTheorem

/-! # Selecting the bounded weak limit in the physical signed grid -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable [Live I B₀ j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}

variable {a₀ b₁ : ℝ}

theorem GridPlan.sequence_essential
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hψ : Inlet.Trace c (copies dom B₀ F j u ψ))
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ)
    (hT : 0 < T) (h₀ : a₀ < b₁)
    (hd : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h))
    (P : ℕ → ∀ h, GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h → Prop)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = b₁-a₀ → ∀ g, P n h g) :
    ∃ (k : ℕ → ℕ) (r : ℕ → ℝ)
      (d : ∀ n, GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D (r n))
      (z : Calibration.Wall L),
      Tendsto r atTop (𝓝[>] 0) ∧
      (∀ n, (k n:ℝ)*r n = b₁-a₀ ∧ 0 < r n ∧ P (k n) (r n) (d n)) ∧
      z ∈ Calibration.essentialBall L (Calibration.correctionConstant gain M B J lo hi * T) ∧
      ‖z‖ ≤ Calibration.correctionConstant gain M B J lo hi * T * Real.sqrt L ∧
      Normalized tube dom y z r (fun n => (d n).packet) := by
  obtain ⟨k,r,hr,hk⟩ := mesh_choice (P := fun n h => ∃ g, P n h g) h₀ (by
    filter_upwards [hd,hp] with h hg hh
    obtain ⟨g⟩ := hg
    exact fun n hn => ⟨g,hh n hn g⟩)
  choose d hwd using fun n => (hk n).2.2
  have hs := Calibration.normalized_weak_subsequence (z := fun n => (d n).packet)
    (M := M) (K := J) tube dom v₀.aligned hψ hy plan.size plan.floor plan.ceiling plan.gain_pos
    hT hr (Eventually.of_forall fun n => (d n).source.sent ((d n).estimates D le_rfl))
  obtain ⟨_,z,p,hp,_,he,_,hz,hn⟩ := hs
  exact ⟨k ∘ p,r ∘ p,fun n => d (p n),z,hr.comp hp.tendsto_atTop,
    fun n => ⟨(hk _).1,(hk _).2.1,hwd _⟩,he,hz,hn⟩

end SingleControl.SignedRealization
