module
public import SingleControl.AppendixWallBalance
public import SingleControl.ConeHeatTrace

/-! All time derivatives of the physical L² realization of an arbitrary
smooth space-time function have arbitrary spatial Sobolev regularity. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}
local notation "μ" => volume.restrict Ω

def dt (g : Flow) (t : ℝ) (x : Plane) := fderiv ℝ (Function.uncurry g) (t,x) (1,0)

theorem dt_smooth (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (Function.uncurry (dt g)) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

variable (dom : Domain Ω Γ)

def sample (hg : ContDiff ℝ ∞ (Function.uncurry g)) (t : ℝ) : Scalar Ω :=
  read dom (smooth_slice hg t).continuous

theorem sample_ae (hg : ContDiff ℝ ∞ (Function.uncurry g)) (t : ℝ) :
    ⇑(sample dom hg t) =ᵐ[μ] g t := read_ae dom _

theorem sample_derivative (hg : ContDiff ℝ ∞ (Function.uncurry g)) (t : ℝ) :
    HasDerivAt (sample dom hg) (sample dom (dt_smooth hg) t) t :=
  Planar.WallData.read_derivative dom (fun r => (smooth_slice hg r).continuous)
    (fun r => (smooth_slice (dt_smooth hg) r).continuous) (dt_smooth hg).continuous
    (smooth_time hg) t

theorem sample_smooth (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (sample dom hg) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing g with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact Planar.WallData.joint_read dom (fun t => (smooth_slice hg t).continuous) hg.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (sample_derivative dom hg t).differentiableAt,by simp,?_⟩
    rw [show deriv (sample dom hg) = _ from
      funext (fun t => (sample_derivative dom hg t).deriv)]
    exact ih (dt_smooth hg)

theorem sample_order (hg : ContDiff ℝ ∞ (Function.uncurry g)) (T : ℝ) (k : ℕ) :
    TimeOrder Ω T k (sample dom hg) := by
  refine ⟨(sample_smooth dom hg).contDiffOn,?_⟩
  intro n t _
  induction n generalizing g with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (order_smooth dom (smooth_slice hg t) k).congr dom (sample_ae dom hg t).symm
  | succ n ih =>
    rw [iteratedDeriv_succ',show deriv (sample dom hg) = _ from
      funext (fun t => (sample_derivative dom hg t).deriv)]
    exact ih (dt_smooth hg)

theorem sample_zero (hg : ContDiff ℝ ∞ (Function.uncurry g)) (h₀ : g t = 0) :
    sample dom hg t = 0 := by
  apply Lp.ext
  have he := sample_ae dom hg t
  rw [h₀] at he
  exact he.trans (Lp.coeFn_zero ℝ 2 μ).symm

end SingleControl.PassiveTrace
