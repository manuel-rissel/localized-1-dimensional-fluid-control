module
public import SingleControl.Theorems.IntegratedCurlVariable
public import SingleControl.Theorems.IntegratedCurlStrong
import Mathlib.Tactic.Positivity

/-! # Mixed terms on bounded families of strong trajectories -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem fourth (dom : Domain Ω Γ) (hκ : 0 < κ) (hμ : κ ≤ μ) (hT : 0 < T)
    (q : CurlPath v) (hg : MemLp G 2 τ) (he : ‖q.z 0‖^2 ≤ E) (hr : cost G 0 T ≤ R) :
    (∫ r in Icc 0 T, ((scalarFour (q.z r))^2)^2) ≤
      ladyConstant^2 * (E + κ⁻¹ * R) * ((E + κ⁻¹ * R)/κ) := by
  obtain ⟨w,hw,hz⟩ := initial_value q hT.le
  have hE := (sq_nonneg _).trans he
  have hR := (cost_nonneg _ _ _).trans hr
  have hB : 0 ≤ E + κ⁻¹ * R := by positivity
  have hb : ‖curl Ω w‖^2 + μ⁻¹ * R ≤ E + κ⁻¹ * R := by rw [hz]; gcongr
  rw [cost,restrict_Ioo_eq_restrict_Icc] at hr
  simp only [← pow_mul,show 2 * 2 = (4:ℕ) by rfl]
  exact (Smoothing.strong_four dom (hκ.trans_le hμ) hT hg hr hB hb q hw).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB hκ hμ) (by positivity))

/-- A kinetic error bound and the fourth power of the reference curl
suffice even when the trajectories have different viscosities. -/
theorem mixed_of_energy (dom : Domain Ω Γ) (hκ : 0 < κ) (hT : 0 < T)
    {L M e : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (he : 0 ≤ e) (q : CurlPath v)
    (hQ : (∫ r in Icc 0 T, ((scalarFour (q.z r))^2)^2) ≤ M)
    (h : ∀ t ∈ Icc 0 T,
      ‖(u.U-v.U) t‖^2 + κ/2 * (∫ r in Icc 0 t, ‖curl Ω ((u.w-v.w) r)‖^2) ≤ L * e) :
    Free.Difference (Icc 0 T)
      (max L M + ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 * (L/(κ/2)))
      e (u.w-v.w) (fun r => (scalarFour (q.z r))^2) := by
  have hd : (∫ r in Icc 0 T, ‖curl Ω ((u.w-v.w) r)‖^2) ≤ (L/(κ/2)) * e := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hκ),mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (h T (right_mem_Icc.mpr hT.le))
  refine Free.difference_of_bounds dom.curl_bijective (hM.trans (le_max_right _ _)) he ?_
    (u.energy.sub v.energy) hd (by positivity) q.four_memLp (hQ.trans (le_max_right _ _))
  filter_upwards [agrees (u := u) (v := v),ae_restrict_mem measurableSet_Icc] with t ht h₁
  rw [← ht]
  exact (le_add_of_nonneg_right
    (mul_nonneg (half_pos hκ).le (integral_nonneg fun _ => sq_nonneg _))).trans
    ((h t h₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he))

theorem uniform_mixed (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hκ : 0 < κ) (H₀ : ℝ) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ D ≥ 0, ∀ {T ν μ : ℝ}, 0 < T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} {v : EnergyVelocity Ω μ T y G},
      MemLp G 2 (volume.restrict (Icc 0 T)) → cost G 0 T ≤ R →
      ∀ q : CurlPath v, ‖q.z 0‖^2 ≤ E →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν T x F),
      MemLp F 2 (volume.restrict (Icc 0 T)) →
      Free.Difference (Icc 0 T) D (penalty x y F G T + (ν-μ)^2)
        (u.w-v.w) (fun r => (scalarFour (q.z r))^2) := by
  let M := ladyConstant^2 * (E + κ⁻¹ * R) * ((E + κ⁻¹ * R)/κ)
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨L,hL,h⟩ := kinetic dom l hκ H₀
    (mul_nonneg (sq_nonneg (Reset.curlConstant dom)) hE) hR
  refine ⟨max L M + ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 * (L/(κ/2)),
    by positivity,?_⟩
  intro T ν μ hT hH hν hμ y G v hg hr q he x F u hf
  obtain ⟨w,hw,hz⟩ := initial_value q hT.le
  have hy := kinetic_le dom w
  rw [hw,hz] at hy
  have hq := fourth dom hκ hμ hT q hg he hr
  exact mixed_of_energy dom hκ hT hL hM (error_nonneg _ _ _ _ _ _ _) q hq
    (h hT hH hν hμ v hg (hy.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))) hr u hf)

end SingleControl.Theorems.IntegratedCurl
