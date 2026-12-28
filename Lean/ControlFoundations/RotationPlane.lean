module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Geometry
public import ControlFoundations.RigidEvolution
public import ControlFoundations.Stationarity
public import ControlFoundations.RotationInterface
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Angular paths and periodic rigid cores

The Euclidean plane is represented by complex numbers for the rotations,
and by the coordinate product for the Navier--Stokes operators. All
transfers of metric bounds explicitly account for these two norms.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RotationPlane

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalStress Periodization PeriodicVortices LargePeriodicStationarity
open CoreTransportSobolev PhysicalQuadratic PhysicalTranslatedInteractions
open TranslatedInteractions Profiles LensRotation RigidCore
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev E := Complex.equivRealProdCLM.symm
abbrev P := Complex.equivRealProdCLM

theorem norm_E (p : Plane) : ‖p‖ ≤ ‖E p‖ := by
  simpa [E] using Complex.equivRealProd_apply_le (E p)

theorem norm_E_sq (p : Plane) : ‖E p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [E, pow_two]

theorem E_rotation (u : Circle) (p : Plane) : E (rotation u p) = (u : ℂ) * E p := by
  apply Complex.ext <;> simp [E,rotation_formula,Complex.mul_re,Complex.mul_im,add_comm]

/-- A rotation about c, at constant signed angular speed κ. -/
def orbit (c z : Plane) (κ t : ℝ) : Plane := c + rotation (Circle.exp (κ*t)) (z-c)

theorem E_orbit (c z : Plane) (κ t : ℝ) :
    E (orbit c z κ t) = Geometry.turn (E c) (Circle.exp (κ*t)) (E z) := by
  simp only [orbit, map_add, E_rotation, map_sub, Geometry.turn, mul_sub]

@[simp] theorem orbit_zero (c z : Plane) (κ : ℝ) : orbit c z κ 0 = z := by
  apply E.injective
  simp [E_orbit]

theorem orbit_one (c z : Plane) (κ : ℝ) :
    orbit c z κ 1 = c + rotation (Circle.exp κ) (z-c) := by simp [orbit]

theorem orbit_radius (c z : Plane) (κ t : ℝ) :
    ‖E (orbit c z κ t - c)‖ = ‖E (z-c)‖ := by
  rw [map_sub,E_orbit,Geometry.norm_turn_sub,map_sub]

theorem orbit_formula (c z : Plane) (κ t : ℝ) :
    orbit c z κ t =
    (c.1 + (Real.cos (κ*t) * (z-c).1 - Real.sin (κ*t) * (z-c).2),
     c.2 + (Real.sin (κ*t) * (z-c).1 + Real.cos (κ*t) * (z-c).2)) := by
  rw [orbit, rotation_formula, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rfl

theorem orbit_smooth (c z : Plane) (κ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (orbit c z κ) := by
  simp_rw [show orbit c z κ = _ from funext (orbit_formula c z κ)]
  fun_prop

theorem orbit_derivative (c z : Plane) (κ t : ℝ) :
    HasDerivAt (orbit c z κ) (κ • J (orbit c z κ t-c)) t := by
  have h : HasDerivAt (fun t : ℝ => κ*t) κ t := by
    simpa using (hasDerivAt_id' t).const_mul κ
  have hs := h.sin
  have hc := h.cos
  have h' := (((hc.mul_const (z-c).1).sub
    (hs.mul_const (z-c).2)).const_add c.1).prodMk
      (((hs.mul_const (z-c).1).add (hc.mul_const (z-c).2)).const_add c.2)
  rw [show orbit c z κ = _ from funext (orbit_formula c z κ)]
  convert h' using 1
  apply Prod.ext <;> simp only [J_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_sub, Prod.snd_sub] <;> ring

/-- A periodized radial cutoff is a rigid rotation near each point
strictly inside its core. -/
theorem large_germ {s : ℝ} (hs : 0 < s) (hsmall : 10*s < 1)
    (c p : Plane) (hp : ‖E (p-c)‖ < 5*s/2) :
    (large hs c : Plane → Plane) =ᶠ[𝓝 p] rotationField c := by
  have hc : Continuous (fun x : Plane => ‖E (x-c)‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hp)] with x hx
  change ‖E (x-c)‖ < 5*s/2 at hx
  have hball := (norm_E (x-c)).trans_lt hx
  have hm : 5*s + ‖x-c‖ < 1 := by linarith
  change PeriodicCutoffs.periodicLarge false s c x = _
  unfold PeriodicCutoffs.periodicLarge
  rw [PeriodicCutoffs.periodize_largeV_eq_translate]
  have he : periodizeVector 1 (RadialCutoffs.largeV false s 0 0) (x-c) = RadialCutoffs.largeV false s 0 0 (x-c) :=
    Prod.ext
      (periodize_eq_of_support_margin zero_lt_one
        (fst_support_bound (PeriodicCutoffs.largeV_centered_support_norm false hs)) _ hm)
      (periodize_eq_of_support_margin zero_lt_one
        (snd_support_bound (PeriodicCutoffs.largeV_centered_support_norm false hs)) _ hm)
  unfold translate
  rw [he, RadialCutoffs.largeV_eq_rotation false hs]
  · simp [rotationField]
  · simp only [sub_zero, ← norm_E_sq, RadialCutoffs.core, Bool.false_eq_true, ↓reduceIte]
    nlinarith [norm_nonneg (E (x-c))]


theorem outerField_germ {s : ℝ} (hs : 0 < s) (hsmall : 10*s < 1)
    (c p : Plane) (hp : ‖E (p-c)‖ < 4*s) :
    (outerField hs c : Plane → Plane) =ᶠ[𝓝 p] rotationField c := by
  have hc : Continuous (fun x : Plane => ‖E (x-c)‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hp)] with x hx
  change ‖E (x-c)‖ < 4*s at hx
  have hball := (norm_E (x-c)).trans_lt hx
  have hm : 5*s + ‖x-c‖ < 1 := by linarith
  change PeriodicCutoffs.periodicLarge true s c x = _
  unfold PeriodicCutoffs.periodicLarge
  rw [PeriodicCutoffs.periodize_largeV_eq_translate]
  have he : periodizeVector 1 (RadialCutoffs.largeV true s 0 0) (x-c) = RadialCutoffs.largeV true s 0 0 (x-c) :=
    Prod.ext
      (periodize_eq_of_support_margin zero_lt_one
        (fst_support_bound (PeriodicCutoffs.largeV_centered_support_norm true hs)) _ hm)
      (periodize_eq_of_support_margin zero_lt_one
        (snd_support_bound (PeriodicCutoffs.largeV_centered_support_norm true hs)) _ hm)
  unfold translate
  rw [he, RadialCutoffs.largeV_eq_rotation true hs]
  · simp [rotationField]
  · simp only [sub_zero, ← norm_E_sq, RadialCutoffs.core, ↓reduceIte]
    nlinarith [norm_nonneg (E (x-c))]

theorem large_E_support {s : ℝ} (hs : 0 < s) (c p : Plane)
    (hp : p ∈ tsupport (RadialCutoffs.largeV false s c.1 c.2)) :
    ‖E (p-c)‖ ≤ 5*s := by
  have h : (p.1-c.1)^2 + (p.2-c.2)^2 ≤ 25*s^2 :=
    RadialCutoffs.largeV_tsupport_subset false s c.1 c.2 hp
  have hsq := norm_E_sq (p-c)
  simp only [Prod.fst_sub,Prod.snd_sub] at hsq
  nlinarith

theorem seed_E_support {R : ℝ} (hR : 0 < R) (c p : Plane)
    (hp : p ∈ tsupport (translate c (Cutoff.smallW R))) :
    ‖E (p-c)‖ ≤ R := by
  have hsub : tsupport (translate c (Cutoff.smallW R)) ⊆ {x : Plane | ‖E (x-c)‖ ≤ R} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
    intro x hx
    have h : (x-c).1^2 + (x-c).2^2 ≤ R^2 :=
      Cutoff.smallW_tsupport_subset R (subset_tsupport _ hx)
    change ‖E (x-c)‖ ≤ R
    nlinarith [norm_E_sq (x-c)]
  exact hsub hp

end ControlFoundations.RotationPlane
