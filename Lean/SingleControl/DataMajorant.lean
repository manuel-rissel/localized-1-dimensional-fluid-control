module
public import SingleControl.DataCurl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint estimate with an affine perturbation in the forcing -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {ν K T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {x y : X Ω} {F G : ℝ → H Ω}
    {a : EnergyVelocity Ω ν T (val Ω x) F} {b : EnergyVelocity Ω ν T (val Ω y) G}


theorem curl_majorant (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (q : CurlPath b) (hg : MemLp G 2 τ)
    {D : ℝ} (hd : 0 ≤ D) :
    ∃ B ≥ (0:ℝ), ∀ {x : X Ω} {F : ℝ → H Ω}
      {a : EnergyVelocity Ω ν T (val Ω x) F} (p : CurlPath a) (A : ℝ),
      MemLp F 2 τ →
      (∀ t ∈ Icc 0 T, (∫ r in Ioc 0 t, ‖F r - G r‖^2) ≤
        A + D * ∫ r in Ioc 0 t, ‖p.z r - q.z r‖^2) →
      ‖p.z T - q.z T‖^2 ≤ B * (‖curl Ω x - curl Ω y‖^2 + curlConstant Ω K ν * A) := by
  let C := curlConstant Ω K ν
  let R := C * ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2
  let H (r : ℝ) := C * D + R * (scalarFour (q.z r))^2
  have hc : 0 ≤ C := curlConstant_nonneg _ _ _
  have hr : 0 ≤ R := mul_nonneg hc (sq_nonneg _)
  have hi : IntegrableOn H (Icc 0 T) :=
    (integrable_const _).add ((q.four_memLp.integrable (by norm_num)).const_mul R)
  refine ⟨Real.exp (∫ t in (0:ℝ)..T, H t),(Real.exp_pos _).le,?_⟩
  intro x F a p A hf h
  let E (t : ℝ) := ‖p.z t - q.z t‖^2
  let m := Free.mixed (a.w-b.w) (fun t => (scalarFour (q.z t))^2)
  have he : ContinuousOn E (Icc 0 T) := (p.continuous.sub q.continuous).norm.pow 2
  refine gronwall_majorant he hi
    (.of_forall fun _ => add_nonneg (mul_nonneg hc hd) (mul_nonneg hr (sq_nonneg _)))
    ?_ T (right_mem_Icc.mpr hT.le)
  intro t ht
  have sub : Ioc (0:ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have he' := ((he.integrableOn_compact (μ := volume) isCompact_Icc).mono_set sub).const_mul (C*D)
  have hm' := ((q.mixed_integrable a).mono_set sub).const_mul C
  have h₁ : (C*D) * (∫ r in Ioc 0 t, E r) + C * (∫ r in Ioc 0 t, m r) ≤
      ∫ r in (0:ℝ)..t, H r * E r := by
    rw [intervalIntegral.integral_of_le ht.1,← integral_const_mul,← integral_const_mul,
      ← integral_add he' hm']
    refine integral_mono_ae (he'.add hm') ((hi.mul_continuousOn he isCompact_Icc).mono_set sub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (mixed_curl_control p q dom hc)]
      with r hh
    unfold H
    rw [add_mul]
    exact add_le_add le_rfl hh
  refine (from_start p q dom l hν hf hg t ht).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left (h t ht) hc
  unfold E m C at *
  linarith only [h₁,h₂]

end SingleControl.Reversal
