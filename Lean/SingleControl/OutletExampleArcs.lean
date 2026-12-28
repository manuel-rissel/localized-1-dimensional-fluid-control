module
public import SingleControl.InvisibleOutlet
public import SingleControl.UnitRegion
public import SingleControl.DensityChoice

/-! # The two disk configurations in the outlet figure

Lengths are arclengths on the unit circle. The inlet spans 156° to
204°. The outlet has half-width 19° and may rotate from 0° to 42°.
-/

@[expose] public noncomputable section
namespace SingleControl.OutletExample
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reflection SingleControl.Invisible
open scoped Topology InnerProductSpace ContDiff Real

def mid : ℝ := 24 * π / 180
def halfWidth : ℝ := 19 * π / 180
def shift : ℝ := 42 * π / 180

theorem mid_pos : 0 < mid := by unfold mid; positivity
theorem width_pos : 0 < halfWidth := by unfold halfWidth; positivity
theorem shift_pos : 0 < shift := by unfold shift; positivity
theorem shift_lt : shift < π := by unfold shift; linarith [Real.pi_pos]

/-- Counterclockwise unit speed with the midpoint at the left end
of the horizontal diameter. -/
def point (t : ℝ) : Plane := (-Real.cos (t-mid), -Real.sin (t-mid))

theorem point_smooth : ContDiff ℝ ∞ point := by unfold point; fun_prop

theorem point_deriv (t : ℝ) : vector (deriv point t) = turn (vector (point t)) := by
  have h := (hasDerivAt_id' t).sub_const mid
  have hd : HasDerivAt point (Real.sin (t-mid), -Real.cos (t-mid)) t := by
    unfold point
    simpa only [Pi.neg_apply,mul_one,neg_neg] using h.cos.neg.prodMk h.sin.neg
  rw [hd.deriv]
  ext i
  fin_cases i <;> simp [point,vector]

theorem point_injective : InjOn point (Ico 0 (2*π)) := by
  intro x hx y hy he
  have hc : Real.cos (x-mid) = Real.cos (y-mid) := neg_injective (congrArg Prod.fst he)
  have hs : Real.sin (x-mid) = Real.sin (y-mid) := neg_injective (congrArg Prod.snd he)
  have hh : Real.cos (x-y) = 1 := by
    rw [show x-y = x-mid-(y-mid) by ring,Real.cos_sub,hc,hs,← sq,← sq,add_comm]
    exact Real.sin_sq_add_cos_sq _
  exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hx.1,hy.2]) (by linarith [hx.2,hy.1])).mp hh)

theorem point_circle (t : ℝ) : Chart.circle (point t) = 0 := by
  simp only [Chart.circle,point,neg_sq,add_comm (Real.cos _ ^ 2),Real.sin_sq_add_cos_sq,
    sub_self]

theorem point_wall (t : ℝ) : point t ∈ frontier Chart.disk := by
  have h := point_circle t
  rw [Chart.circle_eq] at h
  rw [Chart.disk_wall]
  nlinarith [norm_nonneg (LocalizedBoundary.HalfPlane.plane.symm (point t))]

theorem point_norm (t : ℝ) : ‖vector (point t)‖ = 1 := by
  have he : ⟪vector (point t),vector (point t)⟫_ℝ = 1 := by
    rw [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply]
    simp [point,vector,← sq,Real.cos_sq_add_sin_sq]
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (vector (point t))]

end SingleControl.OutletExample
