module
public import SingleControl.PeriodicExtraMirror

/-! # Rigid cores, solenoidality and steady Euler flows in every orientation -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter Metric Planar.Interior Planar.Interior.TwoDisk
open Planar.Interior.Shifts (disk mem_disk)
open FlowAnalysis.PhysicalStress (divergence)
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff Topology ComplexConjugate
local notation "P" => ℝ × ℝ
local notation "Frame" => ℂ ≃ₗᵢ[ℝ] ℂ
variable {z y : P} {m n : ℂ} {b R L r κ η D : ℝ} {u A M C : P → P}


theorem push_smooth (e : Frame) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (push e u) :=
  (axes e).contDiff.comp (hu.comp (axes e.symm).contDiff)

theorem push_steady (e : Frame) (hu : ContDiff ℝ ∞ u) (hs : Steady u) : Steady (push e u) := by
  obtain ⟨a,rfl|rfl⟩ := linear_isometry_complex e
  · rw [push_rotation]
    exact hs.rotate hu (Circle.norm_coe a) 0
  · rw [push_trans,push_rotation]
    exact (mirror_steady hu hs).rotate (push_smooth _ hu) (Circle.norm_coe a) 0

theorem push_sol (e : Frame) (hu : ContDiff ℝ ∞ u) (hs : ∀ x, divergence u x = 0)
    (x : P) : divergence (push e u) x = 0 := by
  obtain ⟨a,rfl|rfl⟩ := linear_isometry_complex e
  · rw [push_rotation,(rotated_derivatives hu (Circle.norm_coe a) 0 x).1,hs]
  · rw [push_trans,push_rotation,
      (rotated_derivatives (push_smooth _ hu) (Circle.norm_coe a) 0 x).1,
      (mirror_derivatives hu _).1,hs]

theorem push_support {x : P} (e : Frame) (hx : x ∈ tsupport (push e u)) :
    axes e.symm x ∈ tsupport u := by
  apply tsupport_comp_subset_preimage u (axes e.symm).continuous
  refine closure_mono ?_ hx
  intro y hy he
  exact hy (by rw [push,show u (axes e.symm y) = 0 from he,map_zero])

theorem push_supported (e : Frame) (hu : Supported (disk z r) u) (hr : 0 < r) :
    Supported (disk (axes e z) r) (push e u) where
  smooth := push_smooth e hu.smooth
  compact := (hu.compact.comp_homeomorph (axes e.symm).toHomeomorph).comp_left (map_zero (axes e))
  inside := by
    intro x hx
    have hm := (axes_disk e hr).mpr (hu.inside (push_support e hx))
    rwa [show axes e (axes e.symm x) = x from axes_cancel e.symm x] at hm
  sol := push_sol e hu.smooth hu.sol

theorem push_core (e : Frame) (hu : Core u m r κ) (hr : 0 < r) (hk : κ ≠ 0) :
    ∃ a ≠ (0:ℝ), Core (push e u) (e m) r a := by
  obtain ⟨a,rfl|rfl⟩ := linear_isometry_complex e
  · refine ⟨κ,hk,?_⟩
    rw [push_rotation]
    simpa only [Planar.Rotations.turn,zero_add,sub_zero,rotation_apply] using
      hu.rotate hr 0 (Circle.norm_coe a)
  · refine ⟨-κ,neg_ne_zero.mpr hk,?_⟩
    rw [push_trans,push_rotation]
    simpa only [Planar.Rotations.turn,zero_add,sub_zero,LinearIsometryEquiv.trans_apply,
      rotation_apply] using (mirror_core hu hr).rotate hr 0 (Circle.norm_coe a)

end SingleControl.PeriodicExtra
