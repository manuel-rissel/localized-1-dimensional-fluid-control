module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RigidPeriodic
public import ControlFoundations.Stationarity
public import FlowAnalysis.PhysicalAffineReference
public import FlowAnalysis.PhysicalTranslatedControl

/-!
# The viscous correction for a circular vortex

The physical negative Laplacian preserves the class of radial vortices.
The full mixed transport of two concentric radial vortices is a gradient,
whose compact potential is constructed from the product of their radial
coefficients. These identities are verified before passing to the torus.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RadialKernel

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalStress Periodization PeriodicVortices LargePeriodicStationarity
open CoreTransportSobolev PhysicalQuadratic PhysicalTranslatedInteractions
open TranslatedInteractions ViscousProfiles VortexTransport PeriodicStationarity
open GlobalBackgroundForces RigidCore RigidPeriodic Profiles
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- The radial coefficient of the physical negative Laplacian. -/
def negCoeff (b : ℝ → ℝ) (q : ℝ) : ℝ :=
  -(8 * deriv b q + 4 * q * deriv (deriv b) q)

theorem negCoeff_contDiff {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (negCoeff b) := by
  have hd := (contDiff_infty_iff_deriv.mp hb).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  exact ((contDiff_const.mul hd).add ((contDiff_const.mul contDiff_id).mul hdd)).neg

theorem negativeLaplacian_slices {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Plane) :
    scalarNegativeLaplacian f p =
      -(deriv (fun t => deriv (fun u => f (u,p.2)) t) p.1 +
        deriv (fun t => deriv (fun u => f (p.1,u)) t) p.2) := by
  change -(fderiv ℝ (directional f (1,0)) p (1,0) +
    fderiv ℝ (directional f (0,1)) p (0,1)) = _
  rw [fderiv_first_eq_deriv_slice ((directional_contDiff hf (1,0)).differentiable (by simp) p),
    fderiv_second_eq_deriv_slice ((directional_contDiff hf (0,1)).differentiable (by simp) p)]
  have hx : (fun t => directional f (1,0) (t,p.2)) =
      fun t => deriv (fun u => f (u,p.2)) t := by
    funext t
    exact fderiv_first_eq_deriv_slice (hf.differentiable (by simp) (t,p.2))
  have hy : (fun t => directional f (0,1) (p.1,t)) =
      fun t => deriv (fun u => f (p.1,u)) t := by
    funext t
    exact fderiv_second_eq_deriv_slice (hf.differentiable (by simp) (p.1,t))
  rw [hx,hy]

theorem negativeLaplacian_radial {b : ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    negativeLaplacian (radialField b) = radialField (negCoeff b) := by
  funext p
  have hd := hb.differentiable (by simp)
  have hd' := (contDiff_infty_iff_deriv.mp hb).2.differentiable
    (by simp) (p.1 ^ 2 + p.2 ^ 2)
  unfold negativeLaplacian
  rw [negativeLaplacian_slices (radialField_contDiff hb).fst,
    negativeLaplacian_slices (radialField_contDiff hb).snd]
  simp only [radialField]
  rw [Radial.radial_laplacian_x hd hd', Radial.radial_laplacian_y hd hd']
  apply Prod.ext <;> simp [Radial.radialX, Radial.radialY, negCoeff] <;> ring

theorem radialField_eq_smul_J (b : ℝ → ℝ) (p : Plane) :
    radialField b p = b (p.1 ^ 2 + p.2 ^ 2) • J p := by
  ext <;> simp [radialField,Radial.radialX,Radial.radialY]

theorem concentric_transport {b g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (p : Plane) :
    transport (radialField b) (radialField g) p = J (radialField (b*g) p) := by
  unfold transport
  rw [radialField_eq_smul_J b, map_smul, radial_rotation_derivative hg,
    radialField_eq_smul_J g, radialField_eq_smul_J (b*g)]
  simp only [map_smul,Pi.mul_apply,smul_smul]

theorem concentric_mixed_gradient {b g : ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (L : ℝ) (p : Plane) :
    physicalMixed (radialField b) (radialField g) p =
      planarGradient (potential (b*g) L) p := by
  rw [physicalMixed,concentric_transport hg,concentric_transport hb,
    mul_comm g b,gradient_potential (b := b*g) (hb.mul hg)]
  module

/-- On a neighborhood of the support of the Laplacian, no other image
of the vortex can contribute to the periodic velocity or its derivatives. -/
theorem germ_periodize_on_laplacian {u : Plane → Plane} {R : ℝ}
    (hsmall : 2*R < 1) (hu : ∀ p, u p ≠ 0 → ‖p‖ ≤ R)
    (p : Plane) (hp : p ∈ tsupport (negativeLaplacian u)) :
    periodizeVector 1 u =ᶠ[𝓝 p] u := by
  have hs : tsupport u ⊆ {p | ‖p‖ ≤ R} :=
    closure_minimal (fun p hp => hu p hp) (isClosed_le continuous_norm continuous_const)
  have hpr : ‖p‖ ≤ R := hs (negativeLaplacian_tsupport_subset u hp)
  have hnear : ∀ᶠ q in 𝓝 p, R + ‖q‖ < 1 :=
    (continuous_const.add continuous_norm).continuousAt.eventually
      (gt_mem_nhds (by linarith : R + ‖p‖ < 1))
  filter_upwards [hnear] with q hq
  exact Prod.ext (periodize_eq_of_support_margin zero_lt_one (fst_support_bound hu) q hq)
    (periodize_eq_of_support_margin zero_lt_one (snd_support_bound hu) q hq)

/-- Compact product potential for the interaction of a circular
velocity with its own physical negative Laplacian. -/
def pressure (b : ℝ → ℝ) (R : ℝ) : Plane → ℝ :=
  potential (b * negCoeff b) (R ^ 2)

theorem pressure_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (pressure b R) :=
  potential_contDiff (b := b * negCoeff b) (hb.mul (negCoeff_contDiff hb)) _

theorem pressure_compact {b : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hz : ∀ q, R ^ 2 ≤ q → b q = 0) : HasCompactSupport (pressure b R) := by
  apply potential_compact hR
  intro q hq
  rw [Pi.mul_apply,hz q hq,zero_mul]

theorem radial_periodic_pressure {b : ℝ → ℝ} {R : ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hR : 0 < R) (hsmall : 2*R < 1)
    (hz : ∀ q, R ^ 2 ≤ q → b q = 0)
    (hu : ∀ p, radialField b p ≠ 0 → ‖p‖ ≤ R) (p : Plane) :
    physicalMixed (periodizeVector 1 (radialField b))
      (negativeLaplacian (periodizeVector 1 (radialField b))) p =
      planarGradient (periodize 1 (pressure b R)) p := by
  have hc : HasCompactSupport (radialField b) := by
    have hs : tsupport (radialField b) ⊆ Metric.closedBall (0 : Plane) R := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro p hp
      simpa only [Metric.mem_closedBall,dist_zero_right] using hu p hp
    exact (isCompact_closedBall (0 : Plane) R).of_isClosed_subset (isClosed_tsupport _) hs
  have hV := radialField_contDiff hb
  have hmix : ∀ x, physicalMixed (periodizeVector 1 (radialField b))
      (negativeLaplacian (radialField b)) x =
      fderiv ℝ (negativeLaplacian (radialField b)) x 0 + planarGradient (pressure b R) x := by
    intro x
    rw [map_zero,zero_add,
      physicalMixed_eq_of_germ (germ_periodize_on_laplacian hsmall hu),
      negativeLaplacian_radial hb]
    exact concentric_mixed_gradient hb (negCoeff_contDiff hb) _ _
  rw [negativeLaplacian_periodize zero_lt_one hc hV]
  have hh := periodic_mixed_of_gradient zero_lt_one
    (periodizeVector 1 (radialField b)) (negativeLaplacian (radialField b))
    (pressure b R) 0 (negativeLaplacian_hasCompactSupport hc)
    (pressure_compact hR hz) (periodizeVector_contDiff zero_lt_one hV hu)
    (negativeLaplacian_contDiff hV) (pressure_smooth hb R)
    (periodizeVector_shift 1 _) hmix p
  simpa only [map_zero,zero_add] using hh

/-- Translating the center translates both the mixed acceleration and
its periodic pressure. -/
theorem radial_kernel (m : ℕ) {b : ℝ → ℝ} {R : ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hR : 0 < R) (hsmall : 2*R < 1)
    (hz : ∀ q, R ^ 2 ≤ q → b q = 0)
    (hu : ∀ p, radialField b p ≠ 0 → ‖p‖ ≤ R)
    (c : Plane) (Y : SmoothField)
    (hY : (Y : Plane → Plane) = translate c (periodizeVector 1 (radialField b))) :
    projectedMixed m Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 := by
  let V : SmoothField := ⟨periodizeVector 1 (radialField b),
    periodizeVector_contDiff zero_lt_one (radialField_contDiff hb) hu,
    periodizeVector_shift 1 _⟩
  let P := translate c (periodize 1 (pressure b R))
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    translate_contDiff c
      (contDiff_periodize zero_lt_one (pressure_compact hR hz) (pressure_smooth hb R))
  have hPp : ∀ p n, P (p + shift 1 n) = P p :=
    translate_periodic c (periodize_shift 1 _)
  have hv : Y = PhysicalTranslation.translate c V := Subtype.ext hY
  have ha : (PhysicalAffineReference.laplacian Y : Plane → Plane) =
      translate c (negativeLaplacian (periodizeVector 1 (radialField b))) := by
    rw [hv]
    exact funext (PhysicalTranslatedControl.negativeLaplacian_translate c V)
  have hmix : physicalMixed Y (PhysicalAffineReference.laplacian Y) = planarGradient P := by
    funext p
    unfold physicalMixed P
    rw [hY,ha,transport_translate,transport_translate,planarGradient_translate]
    exact radial_periodic_pressure hb hR hsmall hz hu (p-c)
  unfold projectedMixed
  rw [planarSobolev_congr m _ _ _ (planarGradient_contDiff hP) _
    (planarGradient_periodic hPp) hmix]
  exact projection_planarGradient m P hP hPp

theorem large_kernel (m : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : 10*s < 1) (c : Plane) :
    projectedMixed m (large hs c) (PhysicalAffineReference.laplacian (large hs c))
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 := by
  have he : RadialCutoffs.largeV false s 0 0 = radialField (RadialCutoffs.rho false s) := by
    funext p
    simp only [RadialCutoffs.largeV,sub_zero,radialField,Radial.radialX,Radial.radialY]
  apply radial_kernel m (RadialCutoffs.rho_contDiff false hs) (show 0 < 5*s by positivity)
    (by linarith) (fun q hq => RadialCutoffs.rho_eq_zero false (by nlinarith)) _ c
  · change periodizeVector 1 (RadialCutoffs.largeV false s c.1 c.2) = _
    rw [PeriodicCutoffs.largeV_eq_translate, periodizeVector_translate, he]
  · rw [← he]
    exact PeriodicCutoffs.largeV_centered_support_norm false hs


theorem outerField_kernel (m : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : 10*s < 1) (c : Plane) :
    projectedMixed m (outerField hs c) (PhysicalAffineReference.laplacian (outerField hs c))
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 := by
  have he : RadialCutoffs.largeV true s 0 0 = radialField (RadialCutoffs.rho true s) := by
    funext p
    simp only [RadialCutoffs.largeV,sub_zero,radialField,Radial.radialX,Radial.radialY]
  apply radial_kernel m (RadialCutoffs.rho_contDiff true hs) (show 0 < 5*s by positivity)
    (by linarith) (fun q hq => RadialCutoffs.rho_eq_zero true (by nlinarith)) _ c
  · change periodizeVector 1 (RadialCutoffs.largeV true s c.1 c.2) = _
    rw [PeriodicCutoffs.largeV_eq_translate, periodizeVector_translate, he]
  · rw [← he]
    exact PeriodicCutoffs.largeV_centered_support_norm true hs

theorem seed_kernel (m : ℕ) {R : ℝ} (hR : 0 < R) (hsmall : 2*R < 1) (d : Plane) :
    projectedMixed m (centeredField hR d)
      (PhysicalAffineReference.laplacian (centeredField hR d))
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 :=
  radial_kernel m (Cutoff.seedCoefficient_contDiff R) hR hsmall
    (fun _ h => Cutoff.seedCoefficient_zero h)
    (smallW_support_norm hR) d (centeredField hR d) (centeredVortex_eq_translate 1 R d)

end ControlFoundations.RadialKernel
