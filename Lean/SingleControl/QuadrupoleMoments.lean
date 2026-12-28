module
public import SingleControl.QuadrupoleRadial
public import Planar.InteriorProof.SeedLift
public import Planar.InteriorProof.PropPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The compact vorticity and all four annihilating moments -/

@[expose] public noncomputable section
namespace SingleControl.Quadrupole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Moments FlowAnalysis.Cutoff FlowAnalysis.TestPrimitive
open scoped Topology InnerProductSpace ContDiff

open Planar.Interior.Shifts (disk)

def D : Set Plane := disk 0 0.54

def zeta (p : Plane) := -(2*p.1*p.2) * coefficient (Planar.Profile.sq p)

theorem disk_sub : D ⊆ Chart.disk := by
  intro p hp
  change Planar.Profile.sq (p-0) < (0.54:ℝ)^2 at hp
  rw [sub_zero] at hp
  rw [Chart.circle_mem,Chart.circle]
  unfold Planar.Profile.sq at hp
  linarith

theorem zeta_smooth : ContDiff ℝ ∞ zeta :=
  (((contDiff_const.mul contDiff_fst).mul contDiff_snd).neg).mul
    (smooth_coefficient.comp Seed.sq_smooth)

theorem zeta_sub : tsupport zeta ⊆ D := by
  have hs : tsupport zeta ⊆ {p : Plane | Planar.Profile.sq p ≤ 0.48^2} := by
    refine closure_minimal ?_ (isClosed_le Seed.sq_smooth.continuous continuous_const)
    intro p hp
    exact (lt_of_not_ge fun he => hp (by rw [zeta,coefficient,seedCoefficient_zero he,mul_zero])).le
  intro p hp
  change Planar.Profile.sq (p-0) < (0.54:ℝ)^2
  rw [sub_zero]
  exact lt_of_le_of_lt (hs hp) (by norm_num)

theorem zeta_compact : HasCompactSupport zeta :=
  Chart.disk_domain.bounded.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) (zeta_sub.trans (disk_sub.trans subset_closure))

theorem zeta_moment (p : Four) : (∫ x, p.eval x * zeta x) = 0 := by
  let u (x : Plane) := (p.constant+p.first*x.1+p.radial*Planar.Profile.sq x) * zeta x
  let v (x : Plane) := p.second*x.2 * zeta x
  have hu : Integrable u :=
    ((continuous_const.add (continuous_const.mul continuous_fst) |>.add
      (continuous_const.mul Seed.sq_smooth.continuous)).mul zeta_smooth.continuous).integrable_of_hasCompactSupport zeta_compact.mul_left
  have hv : Integrable v := ((continuous_const.mul continuous_snd).mul
    zeta_smooth.continuous).integrable_of_hasCompactSupport zeta_compact.mul_left
  have h (y : ℝ → ℝ) (hy : ∀ a, y (-a) = -y a) : ∫ t, y t = 0 := by
    have he := integral_neg_eq_self y volume
    rw [show (fun t => y (-t)) = (fun t => -y t) from funext hy,integral_neg] at he
    linarith
  have he : (fun x => p.eval x * zeta x) = fun x => u x + v x := by
    funext x
    unfold u v Four.eval
    ring
  rw [he,integral_add hu hv]
  rw [Measure.volume_eq_prod ℝ ℝ] at hu hv ⊢
  rw [integral_prod _ hu,integral_prod_symm _ hv]
  have h₁ (x : ℝ) : (∫ y : ℝ, u (x,y)) = 0 := by
    apply h
    intro y
    simp only [u,zeta,Planar.Profile.sq,neg_sq]
    ring
  have h₂ (y : ℝ) : (∫ x : ℝ, v (x,y)) = 0 := by
    apply h
    intro x
    simp only [v,zeta,Planar.Profile.sq,neg_sq]
    ring
  simp only [h₁,h₂,integral_zero,zero_add]

end SingleControl.Quadrupole
