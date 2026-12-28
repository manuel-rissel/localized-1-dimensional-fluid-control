module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Inverse

/-! # An interior estimate of every order for the inverse curl -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

def kernel (ρ : Plane → ℝ) (z : Plane) : ℝ →L[ℝ] Plane :=
  ρ z • ContinuousLinearMap.toSpanSingleton ℝ (J z)

theorem kernel_bound (h : Weight ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ tsupport ρ, ‖kernel ρ z‖ ≤ C := by
  have ho : Continuous (fun z => ‖ρ z‖ * ‖J z‖) := h.smooth.continuous.norm.mul J.continuous.norm
  obtain ⟨C,hC⟩ := h.compact.isCompact.exists_bound_of_continuousOn ho.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun z hz => ?_⟩
  apply le_trans _ (le_max_of_le_right (hC z hz))
  simp [kernel,norm_smul,ContinuousLinearMap.norm_toSpanSingleton]

theorem twist_estimate (h : Weight ρ) (_hc : 0 ≤ C)
    (hC : ∀ z ∈ tsupport ρ, ‖kernel ρ z‖ ≤ C)
    (hf : ContDiff ℝ ∞ f) (ha : ∀ x, Through n f x a) (x : Plane) (t : ℝ) :
    Through n (fun y => twist ρ f y t) x ((volume.real (tsupport ρ)*C)*a) := by
  have h₀ := (ha x).nonneg
  let H (p : Plane × Plane) := ρ p.2 • f (p.1+t • p.2) • J p.2
  have hh : ContDiff ℝ ∞ H :=
    (h.smooth.comp contDiff_snd).smul ((hf.comp (contDiff_fst.add
      (contDiff_snd.const_smul t))).smul (J.contDiff.comp contDiff_snd))
  intro j hj
  have hi : IntegrableOn (fun _ => C*a) (tsupport ρ) :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  refine (integral_bound h.compact.isCompact hh (n := j) (x := x) hi ?_).trans ?_
  · intro z hz
    have ht : Through n (fun y => f (y+t • z)) x a := by
      intro i hi
      rw [iteratedFDeriv_comp_add_right]
      exact ha _ i hi
    have hu : ContDiff ℝ ∞ (fun y => f (y+t • z)) := hf.comp (contDiff_id.add contDiff_const)
    exact ((Through.map (kernel ρ z) hu ht) j hj).trans
      (mul_le_mul_of_nonneg_right (hC z hz) h₀)
  · rw [setIntegral_const,smul_eq_mul,mul_assoc]

theorem correction_estimate (h : Weight ρ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Plane → ℝ}, ContDiff ℝ ∞ f → ∀ {a : ℝ},
      (∀ x, Through n f x a) → ∀ x, Through n (correction ρ f) x (C*a) := by
  obtain ⟨M,hM,hm⟩ := kernel_bound h
  let d := volume.real (tsupport ρ)*M
  refine ⟨d,by unfold d; positivity,?_⟩
  intro f hf a ha x j hj
  have hi : IntegrableOn (fun _ => d*a) (Icc (0:ℝ) 1) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine (integral_bound isCompact_Icc (twist_smooth h hf) (n := j) (x := x) hi
    (fun t _ => twist_estimate h hM hm hf ha x t j hj)).trans ?_
  simp [Real.volume_real_Icc]

theorem value_estimate (dom : Domain Ω Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Plane → ℝ} (hf : Continuous f) {a : ℝ},
      (∀ x, ‖f x‖ ≤ a) → ‖value dom hf‖ ≤ C*a := by
  let _ : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  refine ⟨(measureUnivNNReal μΩ : ℝ) ^ (ENNReal.toReal 2)⁻¹,by positivity,?_⟩
  intro f hf a ha
  apply Lp.norm_le_of_ae_bound ((norm_nonneg _).trans (ha 0))
  filter_upwards [value_ae dom hf] with x hx
  rw [hx]
  exact ha x

/-- Interior bound preserving the exact order of the derivative.
This estimate uses no assertion about differentiability at the wall. -/
theorem inverse_estimate (dom : Domain Ω Γ) (h : Weight ρ) (hD : IsCompact D) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ},
      (∀ x, Through n f x a) → ∀ x ∈ D, Through n (inverse dom h hf.continuous) x (C*a) := by
  obtain ⟨M,hM,hm⟩ := compact_uniform (mean_smooth dom h) hD n
  obtain ⟨V,hV,hv⟩ := value_estimate dom
  obtain ⟨N,hN,hn⟩ := correction_estimate h n
  have h₀ := zero_le_one.trans hM
  refine ⟨V*M+N,by positivity,?_⟩
  intro f hf a ha x hx
  have hc := Through.fixed (mean_smooth dom h) (hm x hx) (value dom hf.continuous)
  refine (Through.sub ((mean_smooth dom h).clm_apply contDiff_const)
    (correction_smooth h hf) hc (hn hf ha x)).mono ?_
  rw [add_mul,mul_right_comm V]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (hv hf.continuous (fun y => (ha y).value)) h₀) _

end Planar.Interior.SmoothReturn
