module
public import SingleControl.Theorems.IntegratedCurlKinetic
import Mathlib.Tactic.Positivity

/-! # The scalar stability inequality with a viscosity error -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem evolution_variable (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hκ : 0 < κ) (hν : κ ≤ ν) (hf : MemLp F 2 τ) (hg : MemLp G 2 τ)
    (p : CurlPath u) (q : CurlPath v) (ht : t ∈ Icc 0 T) :
    ‖p.z t-q.z t‖^2 + κ/2 * cost (p.G-q.G) 0 t ≤ ‖p.z 0-q.z 0‖^2 +
      (LocalizedBoundary.curlConstant Ω K (κ/2) * (cost (F-G) 0 T +
        ∫ r in Icc 0 T, Free.mixed (u.w-v.w) (fun r => (scalarFour (q.z r))^2) r) +
        (κ/2)⁻¹ * (ν-μ)^2 * cost q.G 0 T) := by
  let A := LocalizedBoundary.curlConstant Ω K (κ/2)
  let B := (κ/2)⁻¹ * (ν-μ)^2
  let P := Free.mixed (u.w-v.w) (fun r => (scalarFour (q.z r))^2)
  have hd : ∀ᵐ r ∂τ, DirichletGraph ((p.z-q.z) r) ((p.G-q.G) r) := by
    filter_upwards [p.gradient,q.gradient] with r hr hr' using hr.sub hr'
  have hi : Integrable (fun r => ‖(F-G) r‖^2) τ := (hf.sub hg).integrable_norm_pow (by norm_num)
  have hj : Integrable P τ := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (u.continuous.sub v.continuous)
    refine Free.mixed_integrable (C := M) (e := M) ?_ (u.energy.sub v.energy) q.four_memLp
    filter_upwards [agrees (u := u) (v := v),ae_restrict_mem measurableSet_Icc] with r hr hr'
    rw [← hr,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _ hr') 2
  have hk : Integrable (fun r => ‖q.G r‖^2) τ := q.dissipation.integrable_norm_pow (by norm_num)
  have hb : Integrable (fun r => A * (‖(F-G) r‖^2 + P r) + B * ‖q.G r‖^2) τ :=
    ((hi.add hj).const_mul A).add (hk.const_mul B)
  have hn (r : ℝ) : 0 ≤ A * (‖(F-G) r‖^2 + P r) + B * ‖q.G r‖^2 := by
    have hA : 0 ≤ A := curlConstant_nonneg _ _ _
    unfold P Free.mixed B
    positivity
  refine (integrated_power (ν := κ/2) (p.equation.sub q.equation p.flux q.flux)
    (p.continuous.sub q.continuous) (p.flux.sub q.flux) (p.dissipation.sub q.dissipation)
    hd hb hn ?_ ht).trans_eq ?_
  · filter_upwards [p.gradient,q.gradient,p.agrees,q.agrees] with r hp hq hu hv
    rw [hu] at hp
    rw [hv] at hq
    simp only [P,Free.mixed,Pi.sub_apply,hv]
    exact curl_power dom l hκ hν μ (u.w r) (v.w r) (p.G r) (q.G r) (F r) (G r) hp hq
  · have hij : Integrable (fun r => ‖(F-G) r‖^2 + P r) τ := hi.add hj
    rw [integral_add (hij.const_mul A) (hk.const_mul B),integral_const_mul,
      integral_const_mul,integral_add hi hj,cost,cost,← integral_Icc_eq_integral_Ioo,
      ← integral_Icc_eq_integral_Ioo]
    rfl

theorem initial_value (q : CurlPath v) (hT : 0 ≤ T) :
    ∃ w : X Ω, val Ω w = y ∧ curl Ω w = q.z 0 := by
  obtain ⟨w,hw⟩ := q.strong 0 (left_mem_Icc.mpr hT)
  exact ⟨w,hw.trans v.initial,q.value _ (left_mem_Icc.mpr hT) w hw⟩

/-- At strong initial data the reference enstrophy controls its total
dissipation, which multiplies the squared viscosity difference. -/
theorem gradient_bound (dom : Domain Ω Γ) (hκ : 0 < κ) (hμ : κ ≤ μ) (hT : 0 < T)
    (q : CurlPath v) (hg : MemLp G 2 τ) (he : ‖q.z 0‖^2 ≤ E) (hr : cost G 0 T ≤ R) :
    cost q.G 0 T ≤ (E + κ⁻¹ * R) / κ := by
  obtain ⟨w,hw,hz⟩ := initial_value q hT.le
  subst y
  have h := q.causal_energy dom (hκ.trans_le hμ) hg T (right_mem_Icc.mpr hT.le)
  rw [hz,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at h
  have hm : μ⁻¹ * cost G 0 T ≤ κ⁻¹ * R := by
    have hR := (cost_nonneg _ _ _).trans hr
    have hp := hκ.trans_le hμ
    have h₀ := cost_nonneg G 0 T
    gcongr
  rw [le_div_iff₀ hκ,mul_comm]
  exact (mul_le_mul_of_nonneg_right hμ (cost_nonneg _ _ _)).trans
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (h.trans (add_le_add he hm)))

end SingleControl.Theorems.IntegratedCurl
