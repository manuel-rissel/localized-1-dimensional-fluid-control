module
public import SingleControl.QuadrupoleMoments
public import SingleControl.QuadrupoleGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The explicit smooth stream function on the unit disk -/

@[expose] public noncomputable section
namespace SingleControl.Quadrupole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Moments FlowAnalysis.Cutoff FlowAnalysis.TestPrimitive
open scoped Topology InnerProductSpace ContDiff

open Planar

def profile : Plane → ℝ := radial ∘ Profile.sq
def psi : Plane → ℝ := lin 2 0 * (lin 0 1 * profile)

theorem profile_smooth : ContDiff ℝ ∞ profile := radial_smooth.comp Seed.sq_smooth
theorem psi_smooth : ContDiff ℝ ∞ psi :=
  (lin_smooth 2 0).mul ((lin_smooth 0 1).mul profile_smooth)

theorem psi_eq (p : Plane) : psi p = 2*p.1*p.2 * radial (Profile.sq p) := by
  simp [psi,lin,profile,mul_assoc]

theorem psi_wall (p : Plane) (hp : p ∈ frontier Chart.disk) : psi p = 0 := by
  have he : Profile.sq p = 1 := by
    apply sub_eq_zero.mp
    change Chart.circle p = 0
    rw [Chart.circle_eq,(Chart.disk_wall p).mp hp]
    norm_num
  rw [psi_eq,he,radial_zero,mul_zero]

theorem polar (r θ : ℝ) :
    zeta (r*Real.cos θ,r*Real.sin θ) = -h r * Real.sin (2*θ) ∧
    psi (r*Real.cos θ,r*Real.sin θ) = r^2 * g r * Real.sin (2*θ) := by
  have hs : Profile.sq (r*Real.cos θ,r*Real.sin θ) = r^2 := by
    simp only [Profile.sq,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  rw [psi_eq,zeta,hs,h,g,Real.sin_two_mul]
  constructor <;> dsimp <;> ring

theorem profile_part (p v : Plane) :
    part v profile p = deriv radial (Profile.sq p) * (2*p.1*v.1+2*p.2*v.2) :=
  Seed.radial_part (radial_smooth.differentiable (by simp)) _ _

theorem profile_lap (p : Plane) :
    lap profile p = 4*Profile.sq p*deriv (deriv radial) (Profile.sq p) +
        4*deriv radial (Profile.sq p) := by
  have hd := (contDiff_infty_iff_deriv.mp radial_smooth).2
  have ht := hd.comp Seed.sq_smooth
  have hx : part (1,0) profile = (deriv radial ∘ Profile.sq) * lin 2 0 := by
    funext x
    simp [profile_part,lin]
  have hy : part (0,1) profile = (deriv radial ∘ Profile.sq) * lin 0 2 := by
    funext x
    simp [profile_part,lin]
  rw [lap,hx,hy,part_mul _ ht (lin_smooth 2 0),part_mul _ ht (lin_smooth 0 2)]
  simp only [Pi.add_apply,Pi.mul_apply,part_lin,
    Seed.radial_part (hd.differentiable (by simp)),Function.comp_apply,lin,Profile.sq]
  ring

theorem profile_product (p : Plane) :
    lap psi p = 2*p.1*p.2 * (4*Profile.sq p*deriv (deriv radial) (Profile.sq p) +
      12*deriv radial (Profile.sq p)) := by
  have he : ContDiff ℝ ∞ (lin 0 1 * profile) := (lin_smooth 0 1).mul profile_smooth
  rw [psi,lap_mul_lin _ _ he,
    lap_mul_lin _ _ profile_smooth,part_mul _ (lin_smooth 0 1) profile_smooth,
    part_mul _ (lin_smooth 0 1) profile_smooth]
  simp only [Pi.add_apply,Pi.mul_apply,part_lin,profile_part,profile_lap,lin]
  ring

theorem laplace : planarLap psi = zeta := by
  rw [Shifts.lap_eq _ psi_smooth]
  funext p
  rw [profile_product,zeta]
  rcases mul_eq_zero.mp (radial_equation (Profile.sq p)) with hs|hs
  · have h₁ : p.1 = 0 := by unfold Profile.sq at hs; nlinarith [sq_nonneg p.2]
    rw [h₁]
    ring
  · rw [eq_neg_of_add_eq_zero_left hs]
    ring

end SingleControl.Quadrupole
