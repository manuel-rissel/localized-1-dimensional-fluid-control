module
public import SingleControl.InjectLayer
public import SingleControl.InjectRestriction
public import SingleControl.Bumps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Construction of uniformly scaled lifts for every smooth wall shape -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 360000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {d g ψ : Plane → ℝ} {r : ℝ} {φ : ℝ → ℝ} {V : Plane → Vec}


theorem cutoff_shape : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧
    ∀ t : ℝ, 1 < |t| → φ t = 0 := by
  let χ := Ages.window 0 0
  have hχ : ContDiff ℝ ∞ (⇑χ) := χ.contDiff
  refine ⟨fun t => t*χ t,contDiff_id.mul hχ,by simp,?_,?_⟩
  · have h₀ : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ,Ages.window,Ages.width])
    change deriv ((fun t : ℝ => t) * (⇑χ)) 0 = 1
    simpa only [h₀,one_mul,zero_mul,add_zero,mul_one,zero_add] using
      ((hasDerivAt_id' (0:ℝ)).mul (hχ.differentiable (by simp) 0).hasDerivAt).deriv
  · intro t ht
    change t * χ t = 0
    have he : χ t = 0 := χ.zero_of_le_dist (by simpa [χ,Ages.window,Ages.width,Real.dist_eq] using ht.le)
    rw [he,mul_zero]

theorem outside (hφ : ContDiff ℝ ∞ φ) (hc : ∀ t : ℝ, 1 < |t| → φ t = 0)
    (hd : ContDiff ℝ ∞ d) (hV : ContDiff ℝ ∞ V) (hr : 0 < r) {x : Plane} (hx : r < |d x|) :
    field φ r d V x = 0 ∧ profile φ r d V x = 0 ∧ gradient (profile φ r d V) x = 0 := by
  have hv : field φ r d V =ᶠ[𝓝 x] 0 := by
    filter_upwards [hd.continuous.abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    have ht : 1 < |d y/r| := by rw [abs_div,abs_of_pos hr]; exact (one_lt_div hr).mpr hy
    change (r * φ (d y/r)) • V y = 0
    rw [hc _ ht,mul_zero,zero_smul]
  have hq : profile φ r d V =ᶠ[𝓝 x] 0 := by
    rw [← field_profile hφ hd hV hr]
    filter_upwards [eventually_eventually_nhds.mpr hv] with y hy
    have he : field φ r d V =ᶠ[𝓝 y] 0 := hy
    simp [divergence,he.fderiv_eq (𝕜 := ℝ)]
  refine ⟨hv.self_of_nhds,hq.self_of_nhds,?_⟩
  simp [Spatial.gradient,hq.fderiv_eq (𝕜 := ℝ)]

/-- One extension for each sufficiently small wall thickness, with a
common constant for the scalar, gradient and divergence primitive. -/
theorem scaled_lifts (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ u : Plane → ℝ, EqOn u ψ (frontier Ω) ∧ ∃ L : Lift Ω u, Scaled L K r := by
  obtain ⟨d,hd⟩ := depth_exists dom
  obtain ⟨C,hC,hc⟩ := hd.volume_bound dom
  obtain ⟨φ,hφ,h₀,h₁,hk⟩ := cutoff_shape
  let V := ψ • gradient d
  have hV : ContDiff ℝ ∞ V := hψ.smul (smooth_gradient hd.smooth)
  have hv : HasCompactSupport V := (compact_gradient hd.compact).smul_left
  obtain ⟨M,hM,hm⟩ := layer_bounds dom hφ hd.smooth hV
  refine ⟨C*M^2,by positivity,?_⟩
  filter_upwards [hc,Ioo_mem_nhdsGT zero_lt_one] with r hh hr
  have hr' := hr.1
  have hs : HasCompactSupport (field φ r d V) := hv.smul_left
  obtain ⟨L,hL,hq,hD⟩ := classical_lift Ω (field_smooth hφ hd.smooth hV r) hs
    (field_profile hφ hd.smooth hV hr')
  refine ⟨_,profile_boundary hd h₀ h₁ ψ r,L,mul_nonneg hC (sq_nonneg _),?_,?_,?_⟩
  · have hu := layer_norm L.q hq hd dom
      (fun _ _ hx => (outside hφ hk hd.smooth hV hr' hx).2.1)
      (fun x hx => (hm r (Ioo_subset_Ioc_self hr) x hx).2.1)
    exact hu.trans ((mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring))
  · have hu := layer_norm L.D hD hd dom
      (fun _ _ hx => (outside hφ hk hd.smooth hV hr' hx).2.2)
      (fun x hx => (hm r (Ioo_subset_Ioc_self hr) x hx).2.2)
    exact hu.trans ((mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by field_simp))
  · have hu := layer_norm L.V hL hd dom
      (fun _ _ hx => (outside hφ hk hd.smooth hV hr' hx).1)
      (fun x hx => (hm r (Ioo_subset_Ioc_self hr) x hx).1)
    exact hu.trans ((mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring))

end SingleControl.Injection
