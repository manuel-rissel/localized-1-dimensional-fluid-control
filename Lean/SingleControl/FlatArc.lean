module
public import SingleControl.UnitRegion
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-! # A holomorphic coordinate taking real values on the right semicircle -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open Set Metric Filter Complex
open scoped Topology ContDiff

local notation "𝔻" => ball (0:ℂ) 1
local notation "𝕊" => sphere (0:ℂ) 1

theorem strict_disc {F : ℂ → ℂ} (hf : DiffContOnCl ℂ F 𝔻)
    (hb : ∀ z ∈ 𝕊, ‖F z‖ ≤ 1) (hs : ‖F (-1)‖ < 1) :
    MapsTo F 𝔻 𝔻 := by
  intro z hz
  rw [mem_ball_zero_iff]
  have hc (x : ℂ) (hx : x ∈ 𝔻) : ‖F x‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf
      (by rwa [frontier_ball 0 one_ne_zero]) (subset_closure hx)
  by_contra! h
  have hm : IsMaxOn (norm ∘ F) 𝔻 z := fun x hx => (hc x hx).trans h
  have he := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball hf hz hm
  have he' : F (-1) = F z := he (by rw [closure_ball 0 one_ne_zero]; simp)
  exact hs.not_ge (he'.symm ▸ h)

structure Flat where
  B : ℂ → ℂ
  smooth : ContDiff ℝ ∞ B
  holo : DifferentiableOn ℂ B 𝔻
  pos : ∀ x ∈ 𝔻, 0 < (B x).im
  zero : ∀ x ∈ 𝕊, 0 ≤ x.re → (B x).im = 0
  regular : Function.Injective (fderiv ℝ B 1)

theorem flat : Nonempty Flat := by
  let b : Switched.Stream := ⟨fun x => expNegInvGlue (-x.1),
    expNegInvGlue.contDiff.comp contDiff_fst.neg⟩
  obtain ⟨u,hu,he⟩ := disk_domain.dirichlet_solver b
  obtain ⟨A,hA,ha,hr⟩ := conjugate disk_domain hu
  rw [disk_image] at ha
  have hw (z : ℂ) (hz : z ∈ 𝕊) : (A z).re = expNegInvGlue (-z.re) := by
    have hx := (disk_wall (plane z)).mpr (by rw [plane.symm_apply_apply]; exact mem_sphere_zero_iff_norm.mp hz)
    simpa only [plane.symm_apply_apply] using!
      (hr _ hx.1).trans (he hx)
  let B := fun z => I * A z
  let F := fun z => Complex.exp (-A z)
  have hF : ContDiff ℝ ∞ F := hA.neg.cexp
  have hh : DifferentiableOn ℂ F 𝔻 := ha.neg.cexp
  have hn (z : ℂ) (hz : z ∈ 𝕊) : ‖F z‖ = Real.exp (-expNegInvGlue (-z.re)) := by
    rw [show F z = Complex.exp (-A z) from rfl,Complex.norm_exp,neg_re,hw z hz]
  have hm : MapsTo F 𝔻 𝔻 := by
    apply strict_disc ⟨hh,hF.continuous.continuousOn⟩
    · intro z hz
      rw [hn z hz,Real.exp_le_one_iff]
      exact neg_nonpos.mpr (expNegInvGlue.nonneg _)
    · rw [hn _ (by simp),Real.exp_lt_one_iff]
      exact neg_neg_of_pos (expNegInvGlue.pos_of_pos (by simp))
  have hb (z) : (B z).im = (A z).re := by simp [B]
  have hz (z) (hs : z ∈ 𝕊) (ht : 0 ≤ z.re) : (B z).im = 0 := by
    rw [hb,hw z hs,expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr ht)]
  have hB : ContDiff ℝ ∞ B := contDiff_const.mul hA
  refine ⟨⟨B,hB,ha.const_mul I,?_,hz,?_⟩⟩
  · intro x hx
    rw [hb]
    have h := mem_ball_zero_iff.mp (hm hx)
    rw [show F x = Complex.exp (-A x) from rfl,Complex.norm_exp,neg_re,Real.exp_lt_one_iff] at h
    exact neg_neg_iff_pos.mp h
  have hi : Function.Injective (fderiv ℝ F 1) := by
    have h := disk_domain.interior_schwarz (hF.of_le (by simp))
      (by rwa [disk_image] : DifferentiableOn ℂ F (plane.symm '' disk)) (by rwa [disk_image])
      (plane 1) ((disk_wall _).mpr (by rw [plane.symm_apply_apply,norm_one])) (by
        rw [plane.symm_apply_apply,hn _ (by simp),expNegInvGlue.zero_of_nonpos (by simp)]
        simp)
    rwa [plane.symm_apply_apply] at h
  let H : ℂ → ℂ := fun x => Complex.exp (I*x)
  have hd : ContDiff ℝ ∞ H := (contDiff_const.mul contDiff_id).cexp
  have heq : F = H ∘ B := by funext z; simp [F,H,B,← mul_assoc]
  rw [heq,fderiv_comp _ (hd.differentiable (by simp) _) (hB.differentiable (by simp) _)] at hi
  exact fun x y hxy => hi (congrArg (fderiv ℝ H (B 1)) hxy)

end SingleControl.Chart
