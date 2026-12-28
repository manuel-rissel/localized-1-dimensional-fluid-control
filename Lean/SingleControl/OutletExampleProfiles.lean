module
public import SingleControl.OutletExampleDisk
public import SingleControl.MirrorWall
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The signed arclength profile and the horizontal diameter -/

@[expose] public noncomputable section
namespace SingleControl.OutletExample
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reflection SingleControl.Invisible
open scoped Topology InnerProductSpace ContDiff Real

open SingleControl.Wall
abbrev original := standardDensities left
abbrev shifted := standardDensities moved

/-- Vorticity datum in the figure, in coordinates starting at the inlet endpoint. -/
def spin (t : ℝ) := (t-mid) * standardBump 0 (2*mid) t

theorem parity (a b t : ℝ) : standardBump a b (a+b-t) = standardBump a b t := by
  unfold standardBump arcKernel
  congr 3
  ring

theorem odd (t : ℝ) : spin (2*mid-t) = -spin t := by
  have h := parity 0 (2*mid) t
  rw [zero_add] at h
  rw [spin,spin,h]
  ring

theorem spin_trace : Inlet.Trace left spin := by
  refine ⟨(contDiff_id.sub contDiff_const).mul (standardBump_smooth _ _),?_⟩
  intro t ht
  unfold spin
  rw [standardBump_off (show 0 < 2*mid from left.pos) ht,mul_zero]

theorem moved_trace : Inlet.Trace moved spin := ⟨spin_trace.smooth,spin_trace.off⟩

theorem overlap : Inlet.Overlap shifted spin := by
  have hm : mid ∈ Ioo 0 moved.L := ⟨mid_pos,by change mid < 2*mid; linarith [mid_pos]⟩
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope shifted.u mid_pos
    shifted.smooth_u.continuous.continuousOn
    (shifted.smooth_u.differentiable (by simp)).differentiableOn
  have hi : x ∈ Ioo 0 moved.L := ⟨hx.1,hx.2.trans hm.2⟩
  refine ⟨x,hi,mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx.2.ne)
    (shifted.in_pos _ hi).ne') ?_⟩
  rw [he,shifted.in_off 0 (by simp),sub_zero,sub_zero]
  exact (div_pos (shifted.in_pos _ hm) mid_pos).ne'

def diameter := line 0 (unit 0) (by simp [unit])

theorem diameter_act (x : Plane) : diameter.act x = (x.1,-x.2) := by
  unfold Mirror.act diameter line
  simp only [sub_zero,add_zero,Submodule.reflection_singleton_apply]
  ext <;> simp [vectorEquiv_symm_apply,vectorEquiv_apply,unit,EuclideanSpace.inner_single_left,vector]
  ring

theorem diameter_maps : MapsTo diameter.act Chart.disk Chart.disk := by
  intro x hx
  rw [diameter_act,Chart.circle_mem]
  simpa [Chart.circle] using (Chart.circle_mem x).mp hx

end SingleControl.OutletExample
