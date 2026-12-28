module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierInteraction.Complex
public import FlowAnalysis.PhysicalMeanZeroDensity
public import FlowAnalysis.GlobalBackgroundForces
public import ControlFoundations.PeriodicData

/-!
# Real phases in the smooth periodic velocity space

The unit coordinates are y = x / (2π). We keep the amplitudes unchanged,
so a physical spatial derivative contributes the factor (2π)⁻¹.
-/

@[expose] public section
noncomputable section
namespace Planar.FourierInteraction

open Planar.Fourier FlowAnalysis
open RealSmoothSobolev (SmoothField smooth periodic realize realize_injective)
open PhysicalMeanZeroDensity (lerayField realize_lerayField)
open Periodization (shift)
open ControlFoundations.Registry (period period_pos)

def angle (k : Freq) : Plane →L[ℝ] ℝ := period • phase k

theorem angle_apply (k : Freq) (p : Plane) : angle k p = period * phase k p := rfl

theorem angle_shift (k n : Freq) (p : Plane) :
    angle k (p + shift 1 n) = angle k p + (ip k n : ℝ) * (2 * Real.pi) := by
  have hs : shift 1 n = coords n := by simp [shift, coords]
  rw [hs, map_add, angle_apply k (coords n), phase_coords, mul_comm, period]

theorem angle_add (k l : Freq) (p : Plane) :
    angle (k + l) p = angle k p + angle l p := by
  simp only [angle_apply, phase_add, mul_add]

def harmonicShape (f : Plane → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) : Plane →ₗ[ℝ] SmoothField where
  toFun a := ⟨fun p => f p • a, hs.smul contDiff_const,
    fun p n => congrArg (fun t : ℝ => t • a) (hp p n)⟩
  map_add' a b := Subtype.ext (funext fun p => smul_add (f p) a b)
  map_smul' c a := Subtype.ext (funext fun p => smul_comm (f p) c a)

def cosine (k : Freq) : Plane →ₗ[ℝ] SmoothField :=
  harmonicShape (fun p => Real.cos (angle k p)) ((angle k).contDiff.cos)
    fun p n => by rw [angle_shift, Real.cos_add_int_mul_two_pi]

def sine (k : Freq) : Plane →ₗ[ℝ] SmoothField :=
  harmonicShape (fun p => Real.sin (angle k p)) ((angle k).contDiff.sin)
    fun p n => by rw [angle_shift, Real.sin_add_int_mul_two_pi]

theorem cosine_apply (k : Freq) (a p : Plane) :
    (cosine k a : Plane → Plane) p = Real.cos (angle k p) • a := rfl

theorem sine_apply (k : Freq) (a p : Plane) :
    (sine k a : Plane → Plane) p = Real.sin (angle k p) • a := rfl

private theorem angle_neg (k : Freq) (p : Plane) : angle (-k) p = -angle k p := by
  simp [angle_apply, phase_apply]
  ring

private theorem tangent_neg (k : Freq) : tangent (-k) = -tangent k := by
  ext <;> simp [tangent, coords, turn]

theorem tangent_sub (k l : Freq) : tangent (l - k) = tangent l - tangent k := by
  ext <;> simp [tangent, coords, turn]
  ring

theorem tangent_zero : tangent 0 = 0 := by ext <;> simp [tangent, coords, turn]

/-- The two phases in the manuscript, pulled back to a unit cell. -/
def phases : Modes.Phases SmoothField where
  cosine k := cosine k (tangent k)
  sine k := sine k (tangent k)
  cos_zero := by rw [tangent_zero, map_zero]
  sin_zero := by rw [tangent_zero, map_zero]
  cos_neg k := by
    apply Subtype.ext
    funext p
    change (cosine (-k) (tangent (-k)) : Plane → Plane) p =
      -(cosine k (tangent k) : Plane → Plane) p
    rw [cosine_apply, cosine_apply, angle_neg, Real.cos_neg, tangent_neg, smul_neg]
  sin_neg k := by
    apply Subtype.ext
    funext p
    rw [sine_apply, sine_apply, angle_neg, Real.sin_neg, tangent_neg, neg_smul, smul_neg, neg_neg]

theorem derivative_cosine (k : Freq) (a p d : Plane) :
    fderiv ℝ (cosine k a : Plane → Plane) p d =
      (-Real.sin (angle k p) * (period * phase k d)) • a :=
  congrArg (fun A : Plane →L[ℝ] Plane => A d)
    (((angle k).hasFDerivAt (x := p)).cos.smul_const a).fderiv

theorem derivative_sine (k : Freq) (a p d : Plane) :
    fderiv ℝ (sine k a : Plane → Plane) p d =
      (Real.cos (angle k p) * (period * phase k d)) • a :=
  congrArg (fun A : Plane →L[ℝ] Plane => A d)
    (((angle k).hasFDerivAt (x := p)).sin.smul_const a).fderiv

/-- The actual full-mean projection, as a linear map on smooth fields. -/
def project : SmoothField →ₗ[ℝ] SmoothField where
  toFun := lerayField
  map_add' u v := by
    apply realize_injective 0
    rw [realize_lerayField, map_add, map_add, map_add, realize_lerayField, realize_lerayField]
  map_smul' c u := by
    apply realize_injective 0
    simp only [RingHom.id_apply, realize_lerayField, map_smul,
      ContinuousLinearMap.map_smul_of_tower]

private theorem divergence_tangent (k : Freq) (u : SmoothField) (p : Plane) (c : ℝ)
    (hd : ∀ d, fderiv ℝ (u : Plane → Plane) p d = (c * (period * phase k d)) • tangent k) :
    PhysicalStress.divergence (u : Plane → Plane) p = 0 := by
  have hu := ((smooth u).differentiable (by simp) p).hasFDerivAt
  unfold PhysicalStress.divergence PhysicalStress.directional
  rw [hu.fst.fderiv, hu.snd.fderiv]
  change (fderiv ℝ (u : Plane → Plane) p (1, 0)).1 +
    (fderiv ℝ (u : Plane → Plane) p (0, 1)).2 = 0
  rw [hd, hd]
  simp [phase_apply, tangent, coords, turn]
  ring

theorem cosine_divergence (k : Freq) (p : Plane) :
    PhysicalStress.divergence (cosine k (tangent k)) p = 0 :=
  divergence_tangent k _ p _ (derivative_cosine k _ p)

theorem sine_divergence (k : Freq) (p : Plane) :
    PhysicalStress.divergence (sine k (tangent k)) p = 0 :=
  divergence_tangent k _ p _ (derivative_sine k _ p)

theorem project_cosine (k : Freq) : project (cosine k (tangent k)) = cosine k (tangent k) := by
  apply realize_injective 0
  exact (realize_lerayField 0 _).trans (PhysicalPhaseSpace.projection_realize 0 _ (cosine_divergence k))

theorem project_sine (k : Freq) : project (sine k (tangent k)) = sine k (tangent k) := by
  apply realize_injective 0
  exact (realize_lerayField 0 _).trans (PhysicalPhaseSpace.projection_realize 0 _ (sine_divergence k))

/-- Periodic gradients lie in the kernel of the smooth projection. -/
private theorem project_gradient (u : SmoothField) (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ p n, f (p + shift 1 n) = f p)
    (he : (u : Plane → Plane) = PeriodicStationarity.planarGradient f) :
    project u = 0 := by
  apply realize_injective 0
  rw [map_zero]
  refine (realize_lerayField 0 _).trans ?_
  have h : u = ⟨PeriodicStationarity.planarGradient f,
      PeriodicStationarity.planarGradient_contDiff hf,
      PeriodicStationarity.planarGradient_periodic hp⟩ := Subtype.ext he
  rw [h]
  exact GlobalBackgroundForces.projection_planarGradient 0 f hf hp

theorem project_cosine_longitudinal (k : Freq) : project (cosine k (coords k)) = 0 := by
  apply project_gradient _ (fun p => period⁻¹ * Real.sin (angle k p))
    (contDiff_const.mul (angle k).contDiff.sin)
  · intro p n
    rw [angle_shift, Real.sin_add_int_mul_two_pi]
  funext p
  rw [cosine_apply, PeriodicStationarity.planarGradient,
    ((((angle k).hasFDerivAt (x := p)).sin).const_mul period⁻¹).fderiv]
  have h := period_pos.ne'
  ext <;> simp [angle_apply, phase_apply, coords] <;> field_simp

theorem project_sine_longitudinal (k : Freq) : project (sine k (coords k)) = 0 := by
  apply project_gradient _ (fun p => (-period⁻¹) * Real.cos (angle k p))
    (contDiff_const.mul (angle k).contDiff.cos)
  · intro p n
    rw [angle_shift, Real.cos_add_int_mul_two_pi]
  funext p
  rw [sine_apply, PeriodicStationarity.planarGradient,
    ((((angle k).hasFDerivAt (x := p)).cos).const_mul (-period⁻¹)).fderiv]
  have h := period_pos.ne'
  ext <;> simp [angle_apply, phase_apply, coords] <;> field_simp

theorem projected_cosine (k l : Freq) :
    project ((wedge k l : ℝ) • cosine (k + l) (tangent (l - k))) =
      multiplier k l • phases.cosine (k + l) := by
  rw [← map_smul, decompose, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    project_cosine, project_cosine_longitudinal, smul_zero, add_zero]
  rfl

theorem projected_sine (k l : Freq) :
    project ((wedge k l : ℝ) • sine (k + l) (tangent (l - k))) =
      multiplier k l • phases.sine (k + l) := by
  rw [← map_smul, decompose, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    project_sine, project_sine_longitudinal, smul_zero, add_zero]
  rfl

end Planar.FourierInteraction
