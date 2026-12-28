module
public import SingleControl.Theorems.JointRateData
public import SingleControl.Theorems.CalibrationScalars
import Mathlib.Tactic.Positivity

/-! # A uniform first-order bound for bounded finite lists of calibration data -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {ι : Type} [Fintype ι]
variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : ι → Wall L} {y z : Cone.Rough.BoundaryData c}
  {u : Lp ℝ 2 (time T)} {r : ι → Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}
variable {X₀ : H (interior A)} {ρ : Lp ℝ 2 (time T)} {φ : ℝ → ℝ} {z₀ : Scalar (interior A)}
  {d η : ℝ} {B₁ : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

/-- A single constant for all bounded targets, datum pairs, and packet
answers. It is chosen before the base amplitude and all mesh parameters. -/
theorem list_uniform_answers (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (l : VelocityInterpolation (interior A) K) (y : Cone.Rough.BoundaryData c) (z : ι → Cone.Rough.BoundaryData c)
    (hs : 0 ≤ s) (hT : s < T) (hφ : Continuous φ)
    {A₁ A₂ : ℝ} (hy : ∀ᵐ t ∂volume.restrict (interior A), ‖Y t‖ ≤ A₁)
    (hx : ∀ᵐ t ∂volume.restrict (interior A), ‖X₀ t‖ ≤ A₂) (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂)
    (hN : ∀ v : Scalar (interior A), ∀ᵐ t ∂volume.restrict (interior A), N v t = v t • Y t)
    (a b : ℝ) (ρ : Lp ℝ 2 (time T)) {D₀ F₀ G₀ : ℝ}
    (hD : 0 ≤ D₀) (hF : 0 ≤ F₀) (hG : 0 ≤ G₀) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C₀ ≥ 0, ∀ {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
      {u : Lp ℝ 2 (time T)} {r : ι → Lp ℝ 2 (time T)} {α : ℝ → ℝ}
      {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
      {C : ℝ} {z₀ : Scalar (interior A)},
      ‖x.val‖ ≤ R → ‖j‖ ≤ R → ‖u‖ ≤ R → (∀ i, ‖r i‖ ≤ R) →
      Continuous α → (∀ t ∈ Icc 0 T, |α t| ≤ R) →
      Channel Y α u B C → JointWall.Idle s α (scaled y u + sumTrace z r) →
      JointWall.Reads dom Y x j α (scaled y u + sumTrace z r) z₀ →
    ∃ v W, ∃ p : Cone.Rough.Solution l 1 x.val (fun t => α t • Y) j
        (wallSignal dom c T (scaled y u + sumTrace z r)) v W,
      Mesh.vorticity (interior A) W T = z₀ ∧
      ∀ {η μ d C' : ℝ} {e : ι → Wall L}
        {M : Scalar (interior A) →L[ℝ] H (interior A)}
        {B₁ D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T},
        η ∈ Icc (0:ℝ) 1 → |d| ≤ D₀*η → |μ| ≤ F₀*η → (∀ i, ‖e i‖ ≤ G₀*η) →
        Channel Y (α + d • φ) (u+d • ρ) B₁ C' → Transported D (window a b μ M N) →
        (∀ v : Scalar (interior A), ∀ᵐ t ∂volume.restrict (interior A),
          M v t = v t • (η • X₀ t)) →
        ∀ q : SlotAnswer tube dom l s x j y z (u+d • ρ) r B₁ D e,
          ∃ p' : Cone.Rough.Solution l 1 x.val (packetDrift a b η μ (α+d • φ) Y X₀) j
            (listTrace tube dom (scaled y (u+d • ρ) + sumTrace z r) e r) q.w q.W,
            PathRate p' p (C₀*η) := by
  refine (packet_uniform_mixed T a b hy hx h₁ h₂ hR hφ hD hF).elim ?_
  intro J hJ
  refine hJ.2.elim ?_
  intro D₁ hd
  refine (list_target_norm dom y z T R).elim ?_
  intro S hS
  let F₁ := D₀ * ‖wallSignal dom c T (scaled y ρ)‖ + Fintype.card ι * ‖fullInsertion tube dom‖ * G₀ * R
  have hF₁ : 0 ≤ F₁ := by unfold F₁; positivity
  refine (Theorems.Smoothing.uniform_rate dom hs hT l hJ.1 (max R S) hd.1 hF₁).elim ?_
  intro C₀ hC
  refine ⟨C₀,hC.1,?_⟩
  intro x j u r α B C z₀ hb hj hu hr hα hα' h hi hz
  refine (target_physical (dom := dom) (g := scaled y u + sumTrace z r) h hi hz hs l).elim ?_
  intro v hv
  refine hv.elim ?_
  intro W hp
  have p := hp.1
  refine ⟨v,W,p,hp.2.2,?_⟩
  intro η μ d C' e M B₁ D hη hd' hμ he' h' hw hM q
  refine (hd.2 hα hα').elim ?_
  intro h₀ hv
  refine (hv hη hd' hμ).elim ?_
  intro h₃ hg
  have p' := q.physical h' hw hM hN
  exact ⟨p',hC.2 p h₀ hp.2.1 (le_max_of_le_left hb) (le_max_of_le_left hj)
    (le_max_of_le_right (hS.2 u r hu hr))
    p' h₃ q.final hη.1 hg (list_gap tube dom y z u ρ hR hd' he' hr)⟩

end SingleControl.Calibration
