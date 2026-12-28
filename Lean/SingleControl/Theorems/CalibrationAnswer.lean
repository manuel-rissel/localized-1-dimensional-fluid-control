module
public import SingleControl.Theorems.CalibrationEstimate
public import SingleControl.Theorems.CalibrationScalars
import Mathlib.Tactic.Positivity

/-! # The first-order bound at a fixed target, uniformly in the mesh limit -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}
variable {X₀ : H (interior A)} {ρ : Lp ℝ 2 (time T)} {φ : ℝ → ℝ} {z₀ : Scalar (interior A)}
  {d η : ℝ} {B₁ : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

/-- The target is fixed before the constants are chosen. They work for
every coefficient, multiplier and limit density with the displayed rates. -/
theorem answer_first_order (tube : Tube f A E δ) (l : VelocityInterpolation (interior A) K)
    (h : Channel Y α u B C) (hi : JointWall.Idle s α (scaled y u + scaled z r))
    (hz : JointWall.Reads dom Y x j α (scaled y u + scaled z r) z₀)
    (hs : 0 ≤ s) (hT : s < T) (hα : Continuous α) (hφ : Continuous φ)
    {A₁ A₂ : ℝ} (hy : ∀ᵐ t ∂volume.restrict (interior A), ‖Y t‖ ≤ A₁)
    (hx : ∀ᵐ t ∂volume.restrict (interior A), ‖X₀ t‖ ≤ A₂) (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂)
    (hN : ∀ v : Scalar (interior A), ∀ᵐ t ∂volume.restrict (interior A), N v t = v t • Y t)
    (a b : ℝ) (ρ : Lp ℝ 2 (time T)) {D₀ F₀ G₀ : ℝ}
    (hD : 0 ≤ D₀) (hF : 0 ≤ F₀) (hG : 0 ≤ G₀) :
    ∃ v W, ∃ p : Cone.Rough.Solution l 1 x.val (fun t => α t • Y) j
        (wallSignal dom c T (scaled y u + scaled z r)) v W,
      Mesh.vorticity (interior A) W T = z₀ ∧
      ∃ R ≥ 0, ∀ {η μ d C' : ℝ} {e : Wall L}
        {M : Scalar (interior A) →L[ℝ] H (interior A)}
        {B₁ D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T},
        η ∈ Icc (0:ℝ) 1 → |d| ≤ D₀*η → |μ| ≤ F₀*η → ‖e‖ ≤ G₀*η →
        Channel Y (α + d • φ) (u+d • ρ) B₁ C' → Transported D (window a b μ M N) →
        (∀ v : Scalar (interior A), ∀ᵐ t ∂volume.restrict (interior A),
          M v t = v t • (η • X₀ t)) →
        ∀ q : Answer tube dom l s x j y z (u+d • ρ) r B₁ D e,
          ∃ p' : Cone.Rough.Solution l 1 x.val (packetDrift a b η μ (α+d • φ) Y X₀) j
            (packetTrace tube dom (scaled y (u+d • ρ) + scaled z r) e r) q.w q.W,
            PathRate p' p (R*η) := by
  refine (target_physical (dom := dom) (g := scaled y u + scaled z r) h hi hz hs l).elim ?_
  intro v hv
  refine hv.elim ?_
  intro W hp
  have p := hp.1
  refine ⟨v,W,p,hp.2.2,?_⟩
  refine (packet_mixed T a b hy hx h₁ h₂ hα hφ hD hF).elim ?_
  intro J hJ
  refine hJ.2.elim ?_
  intro D₁ hD₁
  refine hD₁.2.elim ?_
  intro h₀ hd
  let F₁ := D₀ * ‖wallSignal dom c T (scaled y ρ)‖ + ‖fullInsertion tube dom‖ * G₀ * ‖r‖
  have hF₁ : 0 ≤ F₁ := by unfold F₁; positivity
  refine (path_first_order dom hs hT p h₀ hJ.1 hp.2.1 hD₁.1 hF₁).elim ?_
  intro R hR
  refine ⟨R,hR.1,?_⟩
  intro η μ d C' e M B₁ D hη hd' hμ he' h' hw hM q
  refine (hd hη hd' hμ).elim ?_
  intro h₃ hg
  have p' := q.physical h' hw hM hN
  exact ⟨p',hR.2 p' h₃ q.final hη.1 hg (packetTrace_rate tube dom y z u ρ r hd' he')⟩

end SingleControl.Calibration
