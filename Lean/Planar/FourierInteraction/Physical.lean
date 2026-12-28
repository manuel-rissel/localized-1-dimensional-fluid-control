module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierInteraction.Real
public import ControlFoundations.PressureTestBounds
public import ControlFoundations.ForceProjection

/-!
# The physical L² projection in equation (6.3)

The velocity rescaling in the fluid library multiplies amplitudes by the
period. Dividing the input by the period here keeps Jk unchanged. We identify
the real and imaginary mixed derivatives and the result of the actual quotient
L² projection, with no condition on the sum of the two frequencies.
-/

@[expose] public section
noncomputable section
namespace Planar.FourierInteraction

open Planar.Fourier FlowAnalysis ControlFoundations
open RealSmoothSobolev (SmoothField smooth realize)
open ControlFoundations.Registry (period period_pos L2 Torus lift toL2)
open Complex (I)

def physical (u : SmoothField) : C(Torus, Plane) :=
  MomentumPressure.physical (period⁻¹ • u)

theorem lift_physical (u : SmoothField) (x : Plane) :
    lift (physical u) x = (u : Plane → Plane) (period⁻¹ • x) := by
  rw [physical, MomentumPressure.lift_physical, PeriodGeometry.rescale_apply]
  exact smul_inv_smul₀ period_pos.ne' _

private theorem physical_angle (k : Freq) (x : Plane) :
    angle k (period⁻¹ • x) = phase k x := by
  rw [angle_apply, map_smul, smul_eq_mul, mul_inv_cancel_left₀ period_pos.ne']

theorem physical_cosine (k : Freq) (x : Plane) :
    lift (physical (phases.cosine k)) x = Real.cos (phase k x) • tangent k := by
  rw [lift_physical]
  exact (cosine_apply k _ _).trans (by rw [physical_angle])

theorem physical_sine (k : Freq) (x : Plane) :
    lift (physical (phases.sine k)) x = Real.sin (phase k x) • tangent k := by
  rw [lift_physical]
  exact (sine_apply k _ _).trans (by rw [physical_angle])

private theorem derivative_physical (u : SmoothField) (x d : Plane) :
    fderiv ℝ (lift (physical u)) x d =
      period⁻¹ • fderiv ℝ (u : Plane → Plane) (period⁻¹ • x) d := by
  rw [physical, MomentumPressure.lift_physical, PeriodDifferential.fderiv_rescale]
  change fderiv ℝ (period⁻¹ • (u : Plane → Plane)) _ _ = _
  rw [fderiv_const_smul ((smooth u).differentiable (by simp) _)]
  rfl

/-- This is the unprojected physical symmetric convection on the 2π torus. -/
theorem lift_raw (u v : SmoothField) (x : Plane) :
    lift (physical (raw u v)) x =
      fderiv ℝ (lift (physical v)) x (lift (physical u) x) +
      fderiv ℝ (lift (physical u)) x (lift (physical v) x) := by
  rw [lift_physical, raw_apply, smul_add, derivative_physical, derivative_physical,
    lift_physical, lift_physical]

theorem toL2_eq (u : SmoothField) :
    toL2 (physical u) = PhysicalObservations.realization 0 (realize 0 (period⁻¹ • u)) := by
  rw [physical, MomentumPressure.toL2_physical, PhysicalObservations.realization_realize]
  rfl

def embed : SmoothField →ₗ[ℝ] L2 where
  toFun u := toL2 (physical u)
  map_add' u v := by simp only [toL2_eq, smul_add, map_add]
  map_smul' c u := by simp only [RingHom.id_apply, toL2_eq, smul_comm period⁻¹ c, map_smul]

theorem pullback_embed (u : SmoothField) :
    PeriodL2.pullback period_pos (embed u) = (realize 0 u).val := by
  change PeriodL2.pullback period_pos (toL2 (physical u)) = _
  rw [physical, MomentumPressure.toL2_physical, PeriodL2.pullback_smooth period_pos _ 0,
    PeriodFourier.realize_rescale, map_smul, smul_inv_smul₀ period_pos.ne']

theorem project_embed (u : SmoothField) :
    ForceProjection.project (embed u) = embed (project u) := by
  apply (PeriodL2.pullback period_pos).injective
  rw [ForceProjection.pullback_project, pullback_embed, pullback_embed,
    ← TorusSobolev.projection_underlying, ← PhysicalMeanZeroDensity.realize_lerayField]
  rfl

theorem projected_mixed (u v : SmoothField) :
    ForceProjection.project (toL2 (physical (raw u v))) = toL2 (physical (interaction u v)) :=
  project_embed _

/-- Complex mode in the L² space of the problem. -/
def modeL2 (k : Freq) : L2 := embed (phases.cosine k) + I • embed (phases.sine k)

/-- The complex bilinear extension of the actual unprojected convection. -/
def crossL2 (k l : Freq) : L2 :=
  embed (raw (phases.cosine k) (phases.cosine l) - raw (phases.sine k) (phases.sine l)) +
  I • embed (raw (phases.cosine k) (phases.sine l) + raw (phases.sine k) (phases.cosine l))

theorem fourier_mode_interaction_L2 (k l : Freq) :
    ForceProjection.project (crossL2 k l) =
      (I * (multiplier k l : ℂ)) • modeL2 (k + l) := by
  have hcast (r : ℝ) (v : L2) : r • v = (r : ℂ) • v :=
    (IsScalarTower.algebraMap_smul ℂ r v).symm
  rw [crossL2, map_add, map_smul, project_embed, project_embed, raw_real, raw_imaginary,
    map_neg, projected_sine, projected_cosine, map_neg, map_smul, map_smul,
    hcast, hcast, modeL2, smul_add, smul_smul, smul_smul, mul_right_comm I _ I,
    ← pow_two, Complex.I_sq, neg_one_mul, neg_smul, add_comm]

end Planar.FourierInteraction
