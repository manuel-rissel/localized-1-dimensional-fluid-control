module
public import SingleControl.Theorems.JointRateAnswers
public import SingleControl.Theorems.CalibrationMotion
import Mathlib.Tactic.Positivity

/-! # Uniform finite-list calibration at the physical angle and gain -/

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
open SingleControl.Cone.Passive

variable {p : Densities c} {I : SignedRealization.Law p} {F : Finset (SignedRealization.Probe I)}
  {z₀ : Scalar (interior A)} {A₀ : ℝ}

/-- The gain is fixed before the data and the mesh. One constant controls the
whole data ball through the energy norms and the delayed terminal trace. -/
theorem list_uniform_compensated
    (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (l : VelocityInterpolation (interior A) K) (z : ι → Cone.Rough.BoundaryData c)
    (g : Setup f c p I.φ) (m : Cut.OutwardLift p g.Y₀)
    (hs : 0 ≤ s) (hT : s < T)
    (a b κ : ℝ) (β₀ : ↥F → ℝ) (b₀ : ℝ → ℝ)
    (ρ : Lp ℝ 2 (time T)) (W₀ : ℝ) (hA : 0 < A₀) {R : ℝ} (hR : 0 ≤ R) :
    ∃ X₀ : H (interior A),
      (∀ θ : ℝ, ∀ᵐ t ∂volume.restrict (interior A),
        vector (SignedRealization.drift dom m κ β₀ θ A₀ t) = (A₀*θ) • X₀ t) ∧
      ∃ C₀ ≥ 0, ∀ {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
        {u : Lp ℝ 2 (time T)} {r : ι → Lp ℝ 2 (time T)} {α : ℝ → ℝ}
        {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
        {C : ℝ} {z₀ : Scalar (interior A)},
        ‖x.val‖ ≤ R → ‖j‖ ≤ R → ‖u‖ ≤ R → (∀ i, ‖r i‖ ≤ R) →
        Continuous α → (∀ t ∈ Icc 0 T, |α t| ≤ R) →
        Channel g.Y₀ α u B C → JointWall.Idle s α (scaled g.q u + sumTrace z r) →
        JointWall.Reads dom g.Y₀ x j α (scaled g.q u + sumTrace z r) z₀ →
      ∃ v W, ∃ p₀ : Cone.Rough.Solution l 1 x.val (fun t => α t • g.Y₀) j
        (wallSignal dom c T (scaled g.q u + sumTrace z r)) v W,
      Mesh.vorticity (interior A) W T = z₀ ∧
      ∀ {θ C' : ℝ} {e : ι → Wall L}
        {M : Scalar (interior A) →L[ℝ] H (interior A)}
        {B₁ D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T},
        let d := angleCost a b κ A₀ b₀ θ
        let μ := meanShift A₀ b₀ θ
        θ ∈ Icc (0:ℝ) 1 → A₀*θ ≤ 1 → (∀ i, ‖e i‖ ≤ W₀*θ*√L) →
        Channel g.Y₀ (α + d • Clock.refund a) (u+d • ρ) B₁ C' →
        Transported D (window a b μ M g.M) →
        (∀ v : Scalar (interior A), ⇑(M v) =ᵐ[volume.restrict (interior A)]
          fun t => v t • vector (SignedRealization.drift dom m κ β₀ θ A₀ t)) →
        ∀ q : SlotAnswer tube dom l s x j g.q z (u+d • ρ) r B₁ D e,
          ∃ p' : Cone.Rough.Solution l 1 x.val
            (packetDrift a b (A₀*θ) μ (α+d • Clock.refund a) g.Y₀ X₀) j
            (listTrace tube dom (scaled g.q (u+d • ρ) + sumTrace z r) e r) q.w q.W,
            PathRate p' p₀ (C₀*(A₀*θ)) := by
  refine (unit_motion dom m κ β₀).elim ?_
  intro X₀ hx
  refine ⟨X₀,fun θ => hx.2 θ A₀,?_⟩
  refine hx.1.elim ?_
  intro P hP
  refine (profile_bound g.lift dom).elim ?_
  intro H₀ hH
  have hD : 0 ≤ |b-a| * (|κ+1|+|Pulse.mass b₀|) := by positivity
  have hG : 0 ≤ |W₀| * √L / A₀ := by positivity
  refine (list_uniform_answers tube dom l g.q z hs hT (Clock.refund_smooth a).continuous
    hH.2 hP.2 hH.1 hP.1 (setup_multiplier g) a b ρ hD (abs_nonneg (Pulse.mass b₀)) hG hR).elim ?_
  intro C₀ hC
  refine ⟨C₀,hC.1,?_⟩
  intro x j u r α B C z₀ hb hj hu hr hα hα' h hi hz
  refine (hC.2 hb hj hu hr hα hα' h hi hz).elim ?_
  intro v hv
  refine hv.elim ?_
  intro W hW
  refine hW.elim ?_
  intro p₀ hp
  refine ⟨v,W,p₀,hp.1,?_⟩
  intro θ C' e M B₁ D d μ hθ hη he h' hw hM q
  have hm (v : Scalar (interior A)) :
      ∀ᵐ t ∂volume.restrict (interior A), M v t = v t • ((A₀*θ) • X₀ t) := by
    filter_upwards [hM v,hx.2 θ A₀] with t ht ht'
    exact ht.trans (congrArg (v t • ·) ht')
  have he' (i : ι) : ‖e i‖ ≤ (|W₀| * √L/A₀)*(A₀*θ) :=
    correction_first_order hA ((he i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self W₀) hθ.1) (Real.sqrt_nonneg _)))
  exact hp.2 (η := A₀*θ) (d := d) (μ := μ) ⟨mul_nonneg hA.le hθ.1,hη⟩
    (refundCoefficient_bound a b κ b₀ hA.le hθ) (passiveCoefficient_bound b₀ hA.le hθ)
    he' h' hw hm q

end SingleControl.Calibration
