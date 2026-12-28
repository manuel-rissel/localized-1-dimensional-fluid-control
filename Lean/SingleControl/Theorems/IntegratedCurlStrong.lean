module
public import SingleControl.Theorems.IntegratedCurlPower
import Mathlib.Tactic.Positivity

/-! # Uniform comparison after a strong restart -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν K T s a b t E R C : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω ν T y G}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

private theorem initial (q : CurlPath v) (hT : 0 ≤ T) :
    ∃ w : X Ω, val Ω w = y ∧ curl Ω w = q.z 0 := by
  obtain ⟨w,hw⟩ := q.strong 0 (left_mem_Icc.mpr hT)
  exact ⟨w,hw.trans v.initial,q.value _ (left_mem_Icc.mpr hT) w hw⟩

theorem kinetic_le (dom : Domain Ω Γ) (w : X Ω) :
    ‖val Ω w‖^2 ≤ Reset.curlConstant dom ^ 2 * ‖curl Ω w‖^2 := by
  let H := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have h := H.le_opNorm (curl Ω w)
  rw [show H (curl Ω w) = w from reconstruction_curl dom.curl_bijective w] at h
  rw [← mul_pow,Reset.curlConstant,mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (((val Ω).le_opNorm w).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg (val Ω)))) 2

/-- The initial curl difference controls the initial velocity difference. -/
theorem penalty_le (dom : Domain Ω Γ) (hT : 0 ≤ T)
    (p : CurlPath u) (q : CurlPath v) :
    penalty x y F G T ≤ (Reset.curlConstant dom ^ 2 + 1) *
      (‖p.z 0-q.z 0‖^2 + cost (F-G) 0 T) := by
  obtain ⟨w,hw,h₁⟩ := initial p hT
  obtain ⟨z,hz,h₂⟩ := initial q hT
  have h := kinetic_le dom (w-z)
  rw [map_sub,map_sub,hw,hz,h₁,h₂] at h
  unfold penalty
  rw [mul_add]
  exact add_le_add
    (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))
    (le_mul_of_one_le_left (cost_nonneg _ _ _) (le_add_of_nonneg_left (sq_nonneg _)))

/-- At fixed positive viscosity and elapsed time one mixed-term bound
works for every reference path in the initial enstrophy and force balls. -/
theorem mixed_bound (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (hT : 0 < T) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {y : H Ω} {G : ℝ → H Ω} {v : EnergyVelocity Ω ν T y G},
      MemLp G 2 τ → cost G 0 T ≤ R → ∀ q : CurlPath v, ‖q.z 0‖^2 ≤ E →
      ∀ {x : H Ω} {F : ℝ → H Ω} {u : EnergyVelocity Ω ν T x F}, MemLp F 2 τ →
      ∀ p : CurlPath u, Free.Difference (Icc 0 T) C
        (‖p.z 0-q.z 0‖^2 + cost (F-G) 0 T) (u.w-v.w) (fun r => (scalarFour (q.z r))^2) := by
  let H := Reset.curlConstant dom
  obtain ⟨L,hL,hl⟩ := Smoothing.exponent dom hν hT K (H^2 * E) R
  let B := E + ν⁻¹ * R
  let M := ladyConstant^2 * B * (B/ν)
  let D := L * (H^2+1)
  have hB : 0 ≤ B := by unfold B; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max D M + ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 * (D/ν),
    by positivity,?_⟩
  intro y G v hg hr q he x F u hf p
  obtain ⟨w,hw,hz⟩ := initial q hT.le
  have hy : ‖y‖^2 ≤ H^2 * E := by
    have h := kinetic_le dom w
    rw [hw,hz] at h
    exact h.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hm : (∫ r in Icc 0 T, ((scalarFour (q.z r))^2)^2) ≤ M := by
    rw [cost,restrict_Ioo_eq_restrict_Icc] at hr
    rw [← hz] at he
    simp only [← pow_mul,show 2 * 2 = (4:ℕ) by rfl]
    exact Smoothing.strong_four dom hν hT hg hr hB (add_le_add_left he _) q hw
  have hn := add_nonneg (sq_nonneg ‖p.z 0-q.z 0‖) (cost_nonneg (F-G) 0 T)
  refine u.general_difference v hT.le hν (Subset.refl _) ?_ dom.curl_bijective
    q.four_memLp hM hD hn hm
  intro r hrt
  have hp := penalty_le dom hT.le p q
  have hn₀ : 0 ≤ penalty x y F G T := add_nonneg (sq_nonneg _) (cost_nonneg _ _ _)
  rw [show penalty x y F G T = ‖x-y‖^2 + ∫ r in (0:ℝ)..T, ‖F r-G r‖^2 from
    congrArg (‖x-y‖^2 + ·) (cost_eq hT.le (F-G))] at hp hn₀
  unfold D
  rw [mul_assoc L]
  exact (u.forced_stability v dom l hν hf hg r hrt).trans
    (mul_le_mul (hl hg hy hr v r hrt) hp hn₀ hL)

/-- Strong-data stability through every time, including the dissipation. -/
theorem strong (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {y : H Ω} {G : ℝ → H Ω} {v : EnergyVelocity Ω ν T y G},
      MemLp G 2 τ → cost G 0 T ≤ R → ∀ q : CurlPath v, ‖q.z 0‖^2 ≤ E →
      ∀ {x : H Ω} {F : ℝ → H Ω} {u : EnergyVelocity Ω ν T x F}, MemLp F 2 τ →
      ∀ (p : CurlPath u) (t : ℝ), t ∈ Icc 0 T →
      ‖p.z t-q.z t‖^2 + ν * cost (p.G-q.G) 0 t ≤
        C * (‖p.z 0-q.z 0‖^2 + cost (F-G) 0 T) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨D,hD,hd⟩ := mixed_bound dom l hν hT hE hR
  let A := LocalizedBoundary.curlConstant Ω K (ν/2)
  have hA : 0 ≤ A := curlConstant_nonneg _ _ _
  refine ⟨1 + A*(1+(D+D^2)),by positivity,?_⟩
  intro y G v hg hr q he x F u hf p t ht
  have hm := (hd hg hr q he hf p).mixed_le
  have hw := cost_nonneg (F-G) 0 T
  let r := ‖p.z 0-q.z 0‖^2 + cost (F-G) 0 T
  have h₁ : ‖p.z 0-q.z 0‖^2 ≤ r := le_add_of_nonneg_right hw
  have h₂ : cost (F-G) 0 T ≤ r := le_add_of_nonneg_left (sq_nonneg _)
  refine (evolution dom l hν hf hg p q ht).trans ?_
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left (add_le_add h₂ hm) hA)).trans_eq
    (by unfold r; ring)

end SingleControl.Theorems.IntegratedCurl
