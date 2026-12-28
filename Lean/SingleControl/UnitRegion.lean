module
public import SingleControl.SmoothDisc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # The unit disc as a smooth plane domain -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open Set Metric Filter
open scoped Topology ContDiff

def disk := plane.symm ⁻¹' ball (0:ℂ) 1

theorem disk_image : plane.symm '' disk = ball 0 1 :=
  image_preimage_eq _ plane.symm.surjective

theorem disk_wall (x : Plane) : x ∈ frontier disk ↔ ‖plane.symm x‖ = 1 := by
  have h : frontier disk = plane.symm ⁻¹' sphere (0:ℂ) 1 := by
    rw [← frontier_ball 0 one_ne_zero]
    exact (plane.symm.toHomeomorph.preimage_frontier _).symm
  rw [h,mem_preimage,mem_sphere_zero_iff_norm]

def circle (x : Plane) := x.1^2 + x.2^2 - 1

theorem circle_eq (x : Plane) : circle x = ‖plane.symm x‖ ^ 2 - 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change circle x = x.1*x.1 + x.2*x.2 - 1
  simp [circle,pow_two]

theorem circle_mem (x : Plane) : x ∈ disk ↔ circle x < 0 := by
  rw [disk,mem_preimage,mem_ball_zero_iff,circle_eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg (plane.symm x)]

theorem circle_grad (x : Plane) (hx : x ∈ frontier disk) : gradient circle x ≠ 0 := by
  have h (e : Plane) : fderiv ℝ circle x e = 2*x.1*e.1 + 2*x.2*e.2 := by
    have hf := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)).sub_const (1:ℝ)
    change HasFDerivAt circle _ x at hf
    rw [hf.fderiv]
    simp
  intro he
  have h₁ := congrArg (fun v : Vec => v 0) he
  have h₂ := congrArg (fun v : Vec => v 1) he
  simp [Spatial.gradient,h] at h₁ h₂
  have hz : x = 0 := Prod.ext (by simpa using h₁) (by simpa using h₂)
  simpa [hz] using (disk_wall x).mp hx

theorem disk_domain : Domain disk (frontier disk) := by
  have ho : IsOpen disk := isOpen_ball.preimage plane.symm.continuous
  have hn : disk.Nonempty := ⟨0,by simp [disk]⟩
  have hb : Bornology.IsBounded disk := by
    apply ((isCompact_closedBall (0:ℂ) 1).image plane.continuous).isBounded.subset
    exact fun x hx => ⟨plane.symm x,ball_subset_closedBall hx,plane.apply_symm_apply x⟩
  have hconv : Convex ℝ disk := (convex_ball (0:ℂ) 1).linear_preimage
    plane.symm.toLinearEquiv.toLinearMap
  let := hconv.contractibleSpace hn
  refine ⟨ho,hb,hn,inferInstance,?_,⟨univ,isOpen_univ,by simp⟩,?_⟩
  · intro x hx
    exact ⟨circle,by unfold circle; fun_prop,by rw [circle_eq,(disk_wall x).mp hx]; norm_num,
      circle_grad x hx,Eventually.of_forall circle_mem⟩
  · exact ⟨plane 1,(disk_wall _).mpr (by rw [plane.symm_apply_apply,norm_one])⟩

end SingleControl.Chart
