module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Particles
public import Planar.Linearised.Torus.SobolevMotion
public import FlowAnalysis.FlowSobolevGenerator

/-! # The moving transport generator at each Sobolev order

The unit-period velocity is the physical velocity divided by 2π. In the
directional derivative this cancels the factor from differentiating
the unit-period representative of the transported field.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth ofSmooth_dense smooth periodic realize)
open PeriodicForwardFlow (Field)
open FlowSobolevGenerator (generator smoothGenerator generator_ofSmooth)
open CoreTransportSobolev (planarSobolev transport_contDiff transport_periodic)
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)}
local notation "I" => Time S
set_option maxHeartbeats 1300000

private theorem generator_bound (Z : Field) (m : ℕ) :
    ‖generator Z m‖ ≤ SobolevProductEstimates.transportConstant m *
      ‖planarSobolev (m + 2) Z.value Z.smooth Z.periodic‖ := by
  apply RealSmoothSobolev.extendOperator_opNorm_le
  · exact mul_nonneg (SobolevProductEstimates.transportConstant_nonneg m) (norm_nonneg _)
  intro v
  have h := SobolevProductEstimates.norm_quotientTransport_le m
    (SobolevLens.ofPeriodicPlanar Z.value Z.smooth Z.periodic)
    (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v))
  change ‖SmoothSobolev.ofSmoothVector m
    (SobolevLens.ofPeriodicPlanar (PhysicalStress.transport Z.value v)
      (transport_contDiff Z.smooth (smooth v)) (transport_periodic Z.periodic (periodic v)))‖ ≤ _
  rw [SobolevProductEstimates.ofPeriodicPlanar_transport]
  exact h

/-- The generator depends strongly continuously on any jointly smooth
path of unit-period velocities. -/
theorem continuous_generator (Z : ℝ → Field)
    (hZ : ContDiff ℝ ∞ (fun p : ℝ × Plane => (Z p.1).value p.2))
    (m : ℕ) (v : Space (m+1)) : Continuous (fun u => generator (Z u) m v) := by
  apply StrongLinearEvolution.continuous_of_dense_locally_bounded
    (fun u => generator (Z u) m) (ofSmooth (m+1)) (ofSmooth_dense _)
  · intro w
    simp only [generator_ofSmooth]
    apply Continuous.subtype_mk
    apply SmoothSobolevFamily.continuous_planarSobolev m
      (fun r => PhysicalStress.transport (Z r).value w) _ (fun r => (smoothGenerator (Z r) w).property.2)
    exact (((smooth w).fderiv_right (m := ∞) (by simp)).comp contDiff_snd).clm_apply hZ
  · intro r
    have hc := SmoothSobolevFamily.continuous_planarSobolev (m+2)
      (fun u => (Z u).value) hZ (fun u => (Z u).periodic)
    obtain ⟨B, hb⟩ := (isCompact_closedBall r 1).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨SobolevProductEstimates.transportConstant m * B, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds r (by norm_num : (0:ℝ) < 1)] with u hu
    exact (generator_bound (Z u) m).trans
      (mul_le_mul_of_nonneg_left (hb u hu) (SobolevProductEstimates.transportConstant_nonneg m))

variable (A : Operators S Y)

def reference (t : I) : Field where
  value x := period⁻¹ • lift (Y t) (period • x)
  smooth := (contDiff_const (c := period⁻¹)).fun_smul
    ((A.path.slice t).comp ((contDiff_const (c := period)).fun_smul contDiff_id))
  periodic x n := by
    rw [smul_add, PeriodGeometry.smul_shift]
    exact congrArg (fun q => period⁻¹ • Y t q) (PeriodGeometry.toTorus_shift period _ _)

/-- The actual spatial advection Y(t) · ∇, acting componentwise. -/
def advection (m : ℕ) (t : I) : Space (m+1) →L[ℝ] Space m :=
  generator (A.reference t) m

theorem advection_smooth (m : ℕ) (t : I) (v : SmoothField) :
    ∃ w : SmoothField, A.advection m t (ofSmooth (m+1) v) = ofSmooth m w ∧
      ∀ x : Plane, w.val x = fderiv ℝ v.val x (period⁻¹ • lift (Y t) (period • x)) :=
  ⟨smoothGenerator (A.reference t) v, generator_ofSmooth _ _ _, fun _ => rfl⟩

theorem advection_strong (m : ℕ) :
    Continuous (fun p : I × Space (m+1) => A.advection m p.1 p.2) := by
  let Z := fun r => A.reference ⟨Clock.σ S r, Clock.mem A.flow.time r⟩
  have hv : ContDiff ℝ ∞ (fun p : ℝ × Plane => lift (Y (Clock.σ S p.1)) p.2) :=
    contDiffOn_univ.mp (A.path.comp
      (((Clock.smooth S).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p _ => ⟨Clock.mem A.flow.time p.1, mem_univ _⟩))
  have hZ : ContDiff ℝ ∞ (fun p : ℝ × Plane => (Z p.1).value p.2) :=
    (contDiff_const (c := period⁻¹)).fun_smul (hv.comp
      (contDiff_fst.prodMk ((contDiff_const (c := period)).fun_smul contDiff_snd)))
  have he (t : I) : Z (clock S t) = A.reference t :=
    congrArg A.reference (Subtype.ext (Clock.right_inv t.property))
  have hc (v : Space (m+1)) : Continuous (fun t : I => A.advection m t v) := by
    simpa only [Function.comp_def, he, advection] using
      (continuous_generator Z hZ m v).comp (clock S).continuous
  have hcZ := SmoothSobolevFamily.continuous_planarSobolev (m+2)
    (fun u => (Z u).value) hZ (fun u => (Z u).periodic)
  obtain ⟨B, hb⟩ := (isCompact_range (clock S).continuous).exists_bound_of_continuousOn
    hcZ.continuousOn
  apply StrongLinearEvolution.continuous_uncurry _ hc
    (SobolevProductEstimates.transportConstant m * B)
  intro t
  unfold advection
  rw [← he t]
  exact (generator_bound _ _).trans (mul_le_mul_of_nonneg_left (hb _ (mem_range_self t))
    (SobolevProductEstimates.transportConstant_nonneg m))

end Planar.Linearised.Periodic.Operators
