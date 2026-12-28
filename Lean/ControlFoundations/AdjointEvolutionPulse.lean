module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FamilyTransport
public import FlowAnalysis.PhysicalTranslatedControl

/-!
# A return around an arbitrary smooth solenoidal background

In addition to the two pulses along Y and Z the control uses a term
quadratic in the background pulse. Its projection is the prescribed
multiple of B(Y). Both the continuity of the control and the estimate
on differences of amplitudes hold before applying the Leray projection.
-/

@[expose] public section
noncomputable section

namespace ControlFoundations.AdjointEvolution

open FlowAnalysis Set Filter MeasureTheory RealSmoothSobolev TorusSobolev
open PhysicalForcedReference PhysicalPhaseSpace PhysicalQuadratic PhysicalScaling
open ViscousProfiles ReturnClock PhysicalStress ReferenceStability
open PhysicalTranslatedControl (transportField)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 180000

abbrev Plane := ℝ × ℝ

def quadratic (Y : SmoothField) (δ t : ℝ) : SmoothField :=
  (δ⁻¹)^2 • ((returnPulse (t/δ))^2 • transportField Y Y)

def family (Y Z : SmoothField) (a δ : ℝ) : CanonicalLinearizedProjection.Family where
  value t p := ((TwoPulse.force Y Z a δ t + quadratic Y δ t : SmoothField) : Plane → Plane) p
  smooth := by
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => q.1 / δ) :=
      contDiff_fst.div_const δ
    change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
      (TwoPulse.force Y Z a δ q.1 : Plane → Plane) q.2 +
      (δ⁻¹)^2 • ((returnPulse (q.1/δ))^2 • (transportField Y Y : Plane → Plane) q.2))
    exact (TwoPulse.force_joint_smooth Y Z a δ).add
      (contDiff_const.fun_smul (((returnPulse_contDiff.comp ht).pow 2).fun_smul
        ((smooth (transportField Y Y)).comp contDiff_snd)))
  periodic t := periodic (TwoPulse.force Y Z a δ t + quadratic Y δ t)

theorem field_family (Y Z : SmoothField) (a δ t : ℝ) :
    field (family Y Z a δ) t = TwoPulse.force Y Z a δ t + quadratic Y δ t := rfl

theorem force_continuous {K : Type*} [TopologicalSpace K] (Y Z : SmoothField)
    (m : ℕ) (a : C(K,ℝ)) (δ : ℝ) :
    Continuous (fun z : K × Icc (0 : ℝ) δ =>
      realize m (field (family Y Z (a z.1) δ) z.2)) := by
  have ht : Continuous (fun z : K × Icc (0 : ℝ) δ => (z.2 : ℝ) / δ) :=
    (continuous_subtype_val.comp continuous_snd).div_const δ
  simp only [field_family, map_add, quadratic, map_smul]
  have h : Continuous (fun z : K × Icc (0 : ℝ) δ =>
      realize m (TwoPulse.force Y Z (a z.1) δ z.2)) :=
    SmoothFamily.force_continuous Y Z m a δ
  exact h.add
    (continuous_const.smul (((returnPulse_contDiff.continuous.comp ht).pow 2).smul
      continuous_const))

theorem projected_force (Y Z : SmoothField) (a δ t : ℝ) (m : ℕ)
    (hY : Y ∈ solenoidalFields) (hZ : Z ∈ solenoidalFields) :
    projection (m : ℝ) (realize m (field (family Y Z a δ) t)) =
      (δ⁻¹)^2 • (deriv returnPulse (t/δ) • realize m Y) +
        δ⁻¹ • ((a * injectionPulse (t/δ)) • realize m Z) +
        (δ⁻¹)^2 • ((returnPulse (t/δ))^2 • selfConvection m Y (smooth _) (periodic _)) := by
  rw [field_family, map_add, map_add]
  refine congrArg₂ (· + ·) (TwoPulse.projected_force Y Z a δ t m hY hZ) ?_
  change PhysicalReturnForce.projected m (quadratic Y δ t) = _
  simp only [quadratic,map_smul]
  rfl

theorem scaled_force (Y Z : SmoothField) (a ν : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (t : ℝ) (m : ℕ) (hY : Y ∈ solenoidalFields) (hZ : Z ∈ solenoidalFields) :
    projection (m : ℝ) (realize m (field (family Y Z a δ) (δ*t))) =
      scaledAuxiliaryForce m (returnPulse t • Y : SmoothField) (smooth _) (periodic _)
        (deriv returnPulse t • realize m Y)
        (returnPulse t • realize m (TwoPulse.correction ν Y) +
          (a * injectionPulse t) • realize m Z) δ ν := by
  have hv : viscousSobolev m (returnPulse t • Y : SmoothField) (smooth _) (periodic _) =
      returnPulse t • realize m (PhysicalAffineReference.laplacian Y) :=
    viscousSobolev_smul m Y (smooth _) (periodic _) _
  have hB : selfConvection m (returnPulse t • Y : SmoothField) (smooth _) (periodic _) =
      (returnPulse t)^2 • selfConvection m Y (smooth _) (periodic _) :=
    selfConvection_smul m Y (smooth _) (periodic _) _
  rw [projected_force Y Z a δ (δ*t) m hY hZ, mul_div_cancel_left₀ t hδ.ne',
    scaledAuxiliaryForce, hB, hv, TwoPulse.correction, map_smul, neg_smul, smul_neg,
    smul_comm ν (returnPulse t), ← add_assoc (returnPulse t • _), add_neg_cancel, zero_add, smul_add]
  abel

variable {ν : ℝ}

def reference (hν : 0 < ν) (Y Z v : SmoothField)
    (hv : v ∈ solenoidalFields) (a δ : ℝ) : Reference ν δ :=
  (ConstructedSmoothEvolution.smoothForce ν hν).reference v hv (family Y Z a δ) δ

@[simp] theorem reference_initial (hν : 0 < ν) (Y Z v : SmoothField)
    (hv : v ∈ solenoidalFields) (a δ : ℝ) :
    (reference hν Y Z v hv a δ).state 0 = v :=
  (ConstructedSmoothEvolution.smoothForce ν hν).initial v _

/-- The quadratic part is identical for all amplitudes and thus cancels. -/
theorem force_error_bound (hν : 0 < ν) (m : ℕ) (Y Z v : SmoothField)
    (hv : v ∈ solenoidalFields) :
    ∃ C > 0, ∀ a b δ : ℝ, 0 < δ →
      (∫ t in Icc 0 δ, forceError m (reference hν Y Z v hv a δ)
        (reference hν Y Z v hv b δ) t) ≤ C * dist a b := by
  obtain ⟨C,hC,h⟩ := UniformTransport.force_error_bound hν m Y Z
  refine ⟨C,hC,?_⟩
  intro a b δ hδ
  rw [Real.dist_eq, mul_comm C]
  have he : forceError m (reference hν Y Z v hv a δ) (reference hν Y Z v hv b δ) =
      forceError m (TransportAvailability.reference hν Y Z v hv a δ)
        (TransportAvailability.reference hν Y Z v hv b δ) := by
    funext t
    change ‖realize m (field (family Y Z a δ) t - field (family Y Z b δ) t)‖ = _
    rw [field_family,field_family,add_sub_add_right_eq_sub]
    rfl
  rw [he]
  exact h δ hδ v v hv hv a b

end ControlFoundations.AdjointEvolution

