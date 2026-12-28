module
public import SingleControl.CopiesBefore
public import SingleControl.DataEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Opening free gaps while preserving the exact normal integral -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.JointWall
open scoped Topology ContDiff
variable {d a w σ : ℝ} {f : ℝ → ℝ}

structure Density (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nn : ∀ t, 0 ≤ f t
  supp : Function.support f ⊆ Ioo 0 1
  mass : (∫ s in (0:ℝ)..1, f s) = 1

theorem density_push : Density Cone.Transition.ψ := by
  refine ⟨Cone.Transition.smooth,Cone.Transition.nonneg,?_,Cone.Transition.P_one⟩
  exact fun _ h => by_contra fun hn => h (Cone.Transition.outside hn)

theorem density_pull : Density Profiles.ρ := by
  refine ⟨Profiles.ρ_smooth,Profiles.ρ_nonneg,Profiles.ρ_support.subset,?_⟩
  simpa only [Cut.clock,one_mul] using Cut.clock_one 1

abbrev Margin (d : ℝ) := Icc (0:ℝ) (d/4)
def span (d : ℝ) (r : Margin d) := d - 2*r.val

theorem span_pos (hd : 0 < d) (r : Margin d) : 0 < span d r := by
  unfold span
  linarith [r.property.2]

def padded (f : ℝ → ℝ) (w d : ℝ) (r : Margin d) (t : ℝ) :=
  w / span d r * f ((t-r.val) / span d r)

theorem Density.smooth_pad (h : Density f) (w : ℝ) (r : Margin d) :
    ContDiff ℝ ∞ (padded f w d r) :=
  contDiff_const.mul (h.smooth.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem Density.support_pad (h : Density f) (w : ℝ) (hd : 0 < d) (r : Margin d) :
    Function.support (padded f w d r) ⊆ Ioo r.val (d-r.val) := by
  intro t ht
  have hp := span_pos hd r
  have hy := h.supp (show f ((t-r.val)/span d r) ≠ 0 by
    intro hz
    exact ht (by rw [padded,hz,mul_zero]))
  obtain ⟨h₁,h₂⟩ := hy
  rw [lt_div_iff₀ hp,zero_mul] at h₁
  rw [div_lt_iff₀ hp,one_mul,span] at h₂
  constructor <;> linarith

end SingleControl.Reversal
