module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierInteraction.Phases
public import FlowAnalysis.LinearizedVorticityOperator

/-!
# Real and imaginary parts of the symmetric convection

This instantiates the abstract interaction law on actual real smooth periodic
fields. The bilinear operator is constructed from physical transport and the
smooth Leray projection, independently of its values on individual modes.
-/

@[expose] public section
noncomputable section
namespace Planar.FourierInteraction

open Planar.Fourier FlowAnalysis
open RealSmoothSobolev (SmoothField smooth periodic)
open CoreTransportSobolev MixedLinearity
open ControlFoundations.Registry (period period_pos)

def mixed (u v : SmoothField) : SmoothField :=
  ⟨physicalMixed u v, physicalMixed_contDiff (smooth u) (smooth v),
    physicalMixed_periodic (periodic u) (periodic v)⟩

theorem mixed_comm (u v : SmoothField) : mixed u v = mixed v u :=
  Subtype.ext (physicalMixed_comm u v)

theorem mixed_add (u v w : SmoothField) : mixed u (v + w) = mixed u v + mixed u w :=
  Subtype.ext (funext (physicalMixed_add_right
    ((smooth v).differentiable (by simp)) ((smooth w).differentiable (by simp))))

theorem mixed_smul (c : ℝ) (u v : SmoothField) : mixed u (c • v) = c • mixed u v :=
  Subtype.ext (funext (physicalMixed_smul_right ((smooth v).differentiable (by simp)) c))

def raw (u v : SmoothField) : SmoothField := period⁻¹ • mixed u v

theorem raw_apply (u v : SmoothField) (p : Plane) :
    (raw u v : Plane → Plane) p =
      period⁻¹ • (fderiv ℝ (v : Plane → Plane) p ((u : Plane → Plane) p) +
        fderiv ℝ (u : Plane → Plane) p ((v : Plane → Plane) p)) := rfl

/-- The physical interaction in unit coordinates with unscaled velocities. -/
def interaction : Modes.Interaction SmoothField :=
  LinearMap.mk₂ ℝ (fun u v => project (raw u v))
    (by
      intro u v w
      simp only [raw, mixed_comm _ w, mixed_add, smul_add, map_add])
    (by
      intro c u v
      simp only [raw, mixed_comm _ v, mixed_smul, smul_comm period⁻¹ c, map_smul])
    (by
      intro u v w
      simp only [raw, mixed_add, smul_add, map_add])
    (by
      intro c u v
      simp only [raw, mixed_smul, smul_comm period⁻¹ c, map_smul])

theorem interaction_apply (u v : SmoothField) : interaction u v = project (raw u v) := rfl

theorem interaction_mixed (u v : SmoothField) :
    interaction u v = period⁻¹ • LinearizedVorticityOperator.mixed u v := by
  rw [interaction_apply, raw, map_smul]
  rfl

private theorem wedge_swap (k l : Freq) : (wedge l k : ℝ) = -(wedge k l : ℝ) := by
  simp [wedge]
  ring

theorem raw_real (k l : Freq) :
    raw (phases.cosine k) (phases.cosine l) - raw (phases.sine k) (phases.sine l) =
      -((wedge k l : ℝ) • sine (k + l) (tangent (l - k))) := by
  apply Subtype.ext
  funext p
  simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_neg, Pi.neg_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, phases, raw_apply, cosine_apply, sine_apply,
    map_smul, derivative_cosine, derivative_sine, phase_tangent]
  rw [← smul_sub, inv_smul_eq_iff₀ period_pos.ne', angle_add, Real.sin_add,
    tangent_sub, wedge_swap k l]
  module

theorem raw_imaginary (k l : Freq) :
    raw (phases.cosine k) (phases.sine l) + raw (phases.sine k) (phases.cosine l) =
      (wedge k l : ℝ) • cosine (k + l) (tangent (l - k)) := by
  apply Subtype.ext
  funext p
  simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    phases, raw_apply, cosine_apply, sine_apply, map_smul, derivative_cosine, derivative_sine,
    phase_tangent]
  rw [← smul_add, inv_smul_eq_iff₀ period_pos.ne', angle_add, Real.cos_add,
    tangent_sub, wedge_swap k l]
  module

/-- Both real phase identities, with the imaginary unit acting by a quarter turn. -/
theorem fourierLaw : Modes.FourierLaw phases interaction := by
  intro k l
  simp only [Modes.extend, interaction_apply, ← map_sub, ← map_add, raw_real, raw_imaginary,
    map_neg, projected_sine, projected_cosine, neg_smul]

theorem interaction_real (k l : Freq) :
    interaction (phases.cosine k) (phases.cosine l) -
        interaction (phases.sine k) (phases.sine l) =
      (-multiplier k l) • phases.sine (k + l) :=
  (fourierLaw.components k l).1

theorem interaction_imaginary (k l : Freq) :
    interaction (phases.cosine k) (phases.sine l) +
        interaction (phases.sine k) (phases.cosine l) =
      multiplier k l • phases.cosine (k + l) :=
  (fourierLaw.components k l).2

end Planar.FourierInteraction
