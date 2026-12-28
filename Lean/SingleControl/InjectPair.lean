module
public import SingleControl.InjectGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Trace pairing for a weakly differentiable temperature -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


theorem wall_div (Ω : Set Plane) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ V) :
    wallIntegral Ω u V = ∫ x in Ω, divergence (u • V) x := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    rw [div_product hu hv,real_inner_comm,add_comm]

theorem wall_trace (dom : Domain Ω Γ) (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ)
    (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (he : ∀ x ∈ frontier Ω, u x = C*ψ x) :
    wallIntegral Ω u V = C * wallIntegral Ω ψ V := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have h := wall_zero_integral dom (hu.sub (contDiff_const.mul hψ))
    (fun x hx => sub_eq_zero.mpr (he x hx)) hv hk
  have hi : Integrable (fun x => ⟪V x,gradient u x⟫_ℝ + u x*divergence V x)
      (volume.restrict Ω) :=
    (continuous_mem dom ((hv.continuous.inner (continuous_gradient hu)).add
      (hu.continuous.mul (divergence_smooth hv).continuous))).integrable (by norm_num)
  have hj : Integrable (fun x => ⟪V x,gradient ψ x⟫_ℝ + ψ x*divergence V x)
      (volume.restrict Ω) :=
    (continuous_mem dom ((hv.continuous.inner (continuous_gradient hψ)).add
      (hψ.continuous.mul (divergence_smooth hv).continuous))).integrable (by norm_num)
  rw [wallIntegral,wallIntegral,← integral_const_mul,← sub_eq_zero,
    ← integral_sub hi (hj.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_) h
  refine Eventually.of_forall fun x => ?_
  have hg : gradient (fun x => u x-C*ψ x) x = gradient u x - C • gradient ψ x := by
    change gradMap (fderiv ℝ (u - fun x => C*ψ x) x) = gradMap (fderiv ℝ u x) -
      C • gradMap (fderiv ℝ ψ x)
    have hd := hψ.differentiable (by simp) x
    rw [fderiv_sub (hu.differentiable (by simp) x) (hd.const_mul C),
      fderiv_const_mul hd C,map_sub,map_smul]
  simp only [hg,inner_sub_right,real_inner_smul_right]
  ring

theorem wall_product (Ω : Set Plane) (hu : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ V) :
    wallIntegral Ω u (f • V) = wallIntegral Ω (u*f) V := by
  have h : ContDiff ℝ ∞ (f • V) := hf.smul hv
  have h' : ContDiff ℝ ∞ (u*f) := hu.mul hf
  rw [wall_div Ω hu h,wall_div Ω h' hv,smul_smul]

theorem trace_pair (dom : Domain Ω Γ) (hl : LiftGraph x Dg u)
    (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    {E : H Ω} (he : ⇑E =ᵐ[volume.restrict Ω] V)
    {z : Scalar Ω} (hz : ⇑z =ᵐ[volume.restrict Ω] divergence V) :
    ⟪E,Dg⟫_ℝ + ⟪z,x⟫_ℝ = wallIntegral Ω u V := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  obtain ⟨hu,p,G,hp,hx,hd⟩ := hl
  have h₁ := hp.zeroTrace V hv hk
  have h₂ : Integrable (fun x => ⟪V x,G x⟫_ℝ) (volume.restrict Ω) :=
    (L2.integrable_inner (𝕜 := ℝ) E G).congr (he.mono fun _ h => by simp only [h])
  have h₃ : Integrable (fun x => p x*divergence V x) (volume.restrict Ω) :=
    ((Lp.memLp p).integrable_mul (Lp.memLp z)).congr (hz.mono fun _ h => by simp only [Pi.mul_apply,h])
  have h₄ : Integrable (fun x => ⟪V x,gradient u x⟫_ℝ + u x*divergence V x)
      (volume.restrict Ω) :=
    (continuous_mem dom ((hv.continuous.inner (continuous_gradient hu)).add
      (hu.continuous.mul (divergence_smooth hv).continuous))).integrable (by norm_num)
  rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner (𝕜 := ℝ) E Dg)
    (L2.integrable_inner (𝕜 := ℝ) z x),wallIntegral]
  refine Eq.trans (integral_congr_ae ?_) <| (integral_add (h₂.add h₃) h₄).trans ?_
  · filter_upwards [hx,hd,he,hz] with y hx hd he hz
    simp only [Pi.add_apply,hx,hd,he,hz,inner_add_right,Real.inner_apply]
    ring
  · rw [integral_add' h₂ h₃,h₁,neg_add_cancel,zero_add]

end SingleControl.Injection
