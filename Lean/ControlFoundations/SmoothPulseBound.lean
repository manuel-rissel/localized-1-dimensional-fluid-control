module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DirectActuatorPulse
public import FlowAnalysis.IntervalHydrodynamicLimit
public import FlowAnalysis.ReturnClock
public import FlowAnalysis.SmoothForcedEvolution

/-!
# A uniform estimate for a smooth impulse

On the short physical interval [0, δ] use the force
δ⁻¹ j(t/δ) f where j is the smooth unit-mass injection pulse. The
unscaled Hⁿ norms of the initial field and the desired increment are
bounded by M. On the unit interval, the forcing has norm at most
M sup |j|. The high-order energy estimate therefore has the same
threshold for the entire family. Subtracting the primitive of the
forcing leaves a residual of order δ in Hᵐ for n ≥ m+2.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothPulseEstimate

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalStress PhysicalControlReachability PhysicalForcedReference
open PhysicalQuadratic ViscousProfiles ReturnClock DirectActuatorPulse
open HigherEnergyEvolution PhysicalPulseBounds SobolevScale

abbrev Plane := ℝ × ℝ

def scalar (δ t : ℝ) : ℝ := δ⁻¹ * injectionPulse (t/δ)

theorem scalar_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scalar δ) :=
  contDiff_const.mul (injectionPulse_contDiff.comp (contDiff_id.div_const δ))

def family (f : SmoothField) (δ : ℝ) : CanonicalLinearizedProjection.Family where
  value t := (scalar δ t • f : SmoothField)
  periodic t := periodic _
  smooth := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
      scalar δ q.1 • (f : Plane → Plane) q.2)
    exact ((scalar_contDiff δ).comp contDiff_fst).fun_smul ((smooth f).comp contDiff_snd)

theorem field_family (f : SmoothField) (δ t : ℝ) :
    field (family f δ) t = scalar δ t • f := rfl

private theorem equation (n : ℕ) (u f : SmoothField) (hf : f ∈ solenoidalFields)
    {δ : ℝ} (hδ : 0 < δ) (ν r : ℝ) :
    δ • rhs n ν u (field (family f δ) (δ*r)) +
      δ • (ν • viscousSobolev n u (smooth _) (periodic _)) +
      δ • selfConvection n u (smooth _) (periodic _) =
      injectionPulse r • realize n f := by
  rw [rhs,field_family,projection_realize n _ (solenoidalFields.smul_mem _ hf),
    map_smul,scalar,mul_div_cancel_left₀ r hδ.ne',smul_sub,smul_sub,smul_smul,
    ← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]
  abel

theorem high_bound (n : ℕ) (hn : 4 ≤ n) {ν δ M J : ℝ}
    (D : SmoothForcedEvolution.Data ν) (hν : 0 ≤ ν) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hJ : ∀ r ∈ Icc (0 : ℝ) 1, ‖injectionPulse r‖ ≤ J)
    (hs : δ ≤ smallParameterThreshold n 0 (J*M) M)
    (v f : SmoothField) (hv : v ∈ solenoidalFields) (hf : f ∈ solenoidalFields)
    (hvM : ‖realize n v‖ ≤ M) (hfM : ‖realize n f‖ ≤ M) :
    ∀ r ∈ Icc (0 : ℝ) 1, ‖realize n (D.curve v (family f δ) (δ*r))‖ ≤
      uniformHighBound n 0 (J*M) M := by
  let u := D.curve v (family f δ)
  let d := fun t => rhs n ν (u t) (field (family f δ) t)
  apply IntervalHydrodynamicLimit.physical_high_norm_le_of_forced_sobolev_equation n hn
    (fun _ _ => 0) (fun r => (u (δ*r) : Plane → Plane))
    (fun _ => contDiff_const) (fun _ => smooth _)
    (fun _ _ _ => rfl) (fun _ => periodic _)
    (fun _ _ _ => by simp [divergence, PhysicalStress.directional])
    (fun r hr => D.divergence v hv _ _ (mul_nonneg hδ.le hr.1))
    (fun r => δ • d (δ*r)) (fun r => injectionPulse r • realize n f)
    (D := 0) (F := J*M) (M₀ := M) (δ := δ) (ν := ν)
    le_rfl hM hδ.le hν hs
  · intro r _
    change ‖realize (n + 3) (0 : SmoothField)‖ ≤ 0
    rw [map_zero,norm_zero]
  · intro r hr
    exact rescaled_hasDerivAt n u d δ r
      (D.hasDerivAt v hv _ n _ (mul_nonneg hδ.le hr.1))
  · change ‖realize n (D.curve v (family f δ) (δ*0))‖ ≤ M
    rwa [mul_zero,D.initial]
  · intro r _
    rw [mixed_zero_left n (u (δ*r)), add_zero]
    exact equation n (u (δ*r)) f hf hδ ν r
  · intro r hr
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hfM (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hJ r ⟨hr.1,hr.2.le⟩) hM)

/-- A quantitative physical endpoint estimate. The right side does not
depend on the individual initial field or actuator amplitudes. -/
theorem endpoint_error (m n : ℕ) (hn : 4 ≤ n) (hmn : m+2 ≤ n)
    {ν δ M J : ℝ} (D : SmoothForcedEvolution.Data ν)
    (hν : 0 ≤ ν) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hJ : ∀ r ∈ Icc (0 : ℝ) 1, ‖injectionPulse r‖ ≤ J)
    (hs : δ ≤ smallParameterThreshold n 0 (J*M) M)
    (v f : SmoothField) (hv : v ∈ solenoidalFields) (hf : f ∈ solenoidalFields)
    (hvM : ‖realize n v‖ ≤ M) (hfM : ‖realize n f‖ ≤ M) :
    ‖realize m (D.curve v (family f δ) δ) - (realize m v + realize m f)‖ ≤
      δ * residualConstant m ν (uniformHighBound n 0 (J*M) M) := by
  have hhigh := high_bound n hn D hν hδ hM hJ hs v f hv hf hvM hfM
  let u := D.curve v (family f δ)
  let d := fun t => rhs m ν (u t) (field (family f δ) t)
  let R := fun r => smallResidual m (u (δ*r)) (smooth _) (periodic _) δ ν
  let e := fun r => realize m (u (δ*r)) - (realize m v + injectionClock r • realize m f)
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt e (-R r) (Icc 0 1) r := by
    intro r hr
    have he : - R r = δ • d (δ*r) - (0 + injectionPulse r • realize m f) := by
      have h := equation m (u (δ*r)) f hf hδ ν r
      rw [← h]
      unfold R smallResidual d
      rw [smul_add]
      abel
    rw [he]
    exact ((rescaled_hasDerivAt m u d δ r
      (D.hasDerivAt v hv _ m _ (mul_nonneg hδ.le hr.1))).sub
      ((hasDerivAt_const r (realize m v)).add
        ((injectionClock_hasDerivAt r).smul_const (realize m f)))).hasDerivWithinAt
  have hb : ∀ r ∈ Ico (0 : ℝ) 1, ‖-R r‖ ≤
      δ * residualConstant m ν (uniformHighBound n 0 (J*M) M) := by
    intro r hr
    rw [norm_neg]
    apply norm_smallResidual_le m (u (δ*r)) (smooth _) (periodic _) hδ.le hν
    apply (norm_ofSmoothVector_mono hmn
      (SobolevLens.ofPeriodicPlanar (u (δ*r)) (smooth _) (periodic _))).trans
    exact hhigh r ⟨hr.1, hr.2.le⟩
  simpa only [e,u,mul_one,mul_zero,D.initial,injectionClock_one,injectionClock_zero,
    one_smul,zero_smul,add_zero,sub_self,sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one,le_rfl⟩

end ControlFoundations.SmoothPulseEstimate
