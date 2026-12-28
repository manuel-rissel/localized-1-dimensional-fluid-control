module
public import SingleControl.InjectProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Space-time transport estimates in terms of the heat solution -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
local notation "μ" => volume.restrict Ω

def velocity (dom : Domain Ω Γ) (z : ℝ → Scalar Ω) (t : ℝ) :=
  reconstruction dom.curl_bijective (z t)

def load (dom : Domain Ω Γ) (z w : ℝ → Scalar Ω) (t : ℝ) :=
  advect (velocity dom z t) (w t)

/-- The product of the energy and vorticity norms controls the square
of the L⁴ velocity norm. This admits boundary layers whose vorticity
norm diverges as their thickness shrinks. -/
structure Bounded (dom : Domain Ω Γ) (S A : ℝ) (z : ℝ → Scalar Ω) : Prop where
  measurable : AEStronglyMeasurable z (volume.restrict (Icc 0 S))
  bound : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ‖val Ω (velocity dom z t)‖ * ‖z t‖ ≤ A

def factor (dom : Domain Ω Γ) :=
  ‖val Ω‖ * ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖

theorem factor_nonneg (dom : Domain Ω Γ) : 0 ≤ factor dom := by unfold factor; positivity

theorem heat_bounded (dom : Domain Ω Γ) (p : HeatPath 1 S x J) (hj : MemLp J 2 τ) (hS : 0 < S)
    (he : ‖x‖^2 + work S J ≤ M) :
    Bounded dom S (factor dom * M) p.z := by
  refine ⟨p.continuous.aestronglyMeasurable measurableSet_Icc,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hv := (heat_control p hj hS he).1 t ht
  let L := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have hh : ‖val Ω (velocity dom p.z t)‖ ≤ factor dom * ‖p.z t‖ := by
    rw [factor,mul_assoc]
    exact ((val Ω).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg (val Ω)))
  exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
    ((show factor dom * ‖p.z t‖ * ‖p.z t‖ = factor dom * ‖p.z t‖^2 by ring).le.trans
      (mul_le_mul_of_nonneg_left hv (factor_nonneg _)))

theorem load_estimate (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (ha : 0 ≤ A) (hu : Bounded dom S A z) (hw : Mixed S B w) :
    MemLp (load dom z w) 2 τ ∧ work S (load dom z w) ≤ K*A*B := by
  have hm := product_aestronglyMeasurable l
    ((reconstruction dom.curl_bijective).continuous.comp_aestronglyMeasurable hu.measurable)
    hw.measurable hw.fourth
  have hk := l.nonneg
  have hd : ∀ᵐ t ∂τ, ‖load dom z w t‖^2 ≤ K*A*scalarFour (w t)^2 := by
    filter_upwards [hu.bound,hw.fourth] with t ht hi
    have h := product_sq l (velocity dom z t) hi
    unfold velocity at h ht
    rw [curl_reconstruction,mul_assoc K] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht hk) (sq_nonneg _))
  have hI := hw.integrable.const_mul (K*A)
  have hi : Integrable (fun t => ‖load dom z w t‖^2) τ :=
    hI.mono' (hm.norm.pow 2) (hd.mono fun t h => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hi,?_⟩
  have h := integral_mono_ae hi hI hd
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hw.bound (mul_nonneg hk ha))

theorem load_sub_left (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hw : Mixed S B w) : load dom (z-P) w =ᵐ[τ] load dom z w - load dom P w := by
  filter_upwards [hw.fourth] with t ht
  apply Lp.ext
  suffices ∀ᵐ x ∂μ, load dom (z-P) w t x = (load dom z w t - load dom P w t) x from this
  have he : velocity dom (z-P) t = velocity dom z t - velocity dom P t :=
    map_sub _ _ _
  have hv := Lp.coeFn_sub (val Ω (velocity dom z t)) (val Ω (velocity dom P t))
  unfold load
  filter_upwards [product_ae l (velocity dom (z-P) t) ht,product_ae l (velocity dom z t) ht,
    product_ae l (velocity dom P t) ht,hv,
    Lp.coeFn_sub (advect (velocity dom z t) (w t)) (advect (velocity dom P t) (w t))]
      with x h₁ h₂ h₃ h₄ h₅
  rw [h₅,Pi.sub_apply,h₁,h₂,h₃,he,map_sub,h₄,Pi.sub_apply,smul_sub]

theorem load_sub_right (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hw : Mixed S B w) (hp : Mixed S A P) :
    load dom z (w-P) =ᵐ[τ] load dom z w - load dom z P := by
  filter_upwards [hw.fourth,hp.fourth] with t ht hu
  have hs : MemLp ⇑((w-P) t) 4 μ := (ht.sub hu).ae_eq (Lp.coeFn_sub _ _).symm
  apply Lp.ext
  change ∀ᵐ x ∂μ, load dom z (w-P) t x = (load dom z w t - load dom z P t) x
  unfold load
  let u := velocity dom z t
  filter_upwards [product_ae l u hs,product_ae l u ht,product_ae l u hu,
    Lp.coeFn_sub (w t) (P t),Lp.coeFn_sub (advect u (w t)) (advect u (P t))]
      with x h₁ h₂ h₃ h₄ h₅
  change advect u ((w-P) t) x = (advect u (w t) - advect u (P t)) x
  rw [h₁,h₅,Pi.sub_apply,Pi.sub_apply,h₂,h₃,h₄,Pi.sub_apply,sub_smul]

end SingleControl.Injection
