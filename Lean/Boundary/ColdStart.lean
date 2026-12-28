module
public import Boundary.WallLinear
public import Boundary.DriftSolve

/-!
# Smooth initial data for the homogeneous comparison

Subtracting the solution driven by the same force with zero initial
value leaves a homogeneous equation. Contraction bounds the error made
by replacing its initial value with a smooth compactly supported test.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

theorem WeakDirichlet.smooth_start {Ω Γ : Set Plane} (dom : Domain Ω Γ)
    {ν b S δ : ℝ} {F : ℝ → H Ω} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
    {z v : ℝ → Scalar Ω} {G V : ℝ → H Ω}
    (hz : WeakDirichlet ν b S δ F D z G) (hv : WeakDirichlet ν b S δ F D v V)
    (hf : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S)))
    (hν : 0 < ν) (hδ : 0 < δ) (hS : 0 < S) (h0 : v 0 = 0) (q : TestSpace Ω) :
    ∃ h W, WallPath (δ*ν) S D h W (fun _ _ => 0) ∧ h 0 = q.val ∧
      ‖z S - v S - h S‖ ≤ ‖z 0 - q.val‖ := by
  have hzero : MemLp (fun _ : ℝ => (0 : H Ω)) 2 (volume.restrict (Icc 0 S)) :=
    memLp_const _
  obtain ⟨h,W,hh,hq⟩ := dom.drift_solution (b := b) hν hS hδ 0 hzero D hz.bound hz.drift q.val
  refine ⟨h,W,hh.wall,hq,?_⟩
  simpa only [Pi.sub_apply,h0,sub_zero,hq] using
    (hz.sub hv hf).contraction hh hzero hν hδ (right_mem_Icc.mpr hS.le)

theorem test_bound {Ω : Set Plane} (q : TestSpace Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict Ω, |q.val x| ≤ M := by
  obtain ⟨hs,hk,_,he⟩ := representative_represents q
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hs.continuous
  refine ⟨M,(norm_nonneg _).trans (hM 0),?_⟩
  filter_upwards [he] with x hx
  rw [← hx,← Real.norm_eq_abs]
  exact hM x

end LocalizedBoundary
