module
public import Boundary.ForcedDifference
import Mathlib.Tactic.Linarith

/-! # Regularizing the norm of an energy error -/

@[expose] public noncomputable section
namespace SingleControl.JumpEnergy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {T t c δ : ℝ} {p q M R : ℝ → ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem sqrt_ac (hq : AbsolutelyContinuousOnInterval q 0 T)
    (hδ : 0 < δ) (h : ∀ s ∈ uIcc 0 T, δ ≤ q s) :
    AbsolutelyContinuousOnInterval (fun s => Real.sqrt (q s)) 0 T := by
  obtain ⟨B,hB⟩ := hq.exists_bound
  have hd : ContDiffOn ℝ 1 Real.sqrt (Icc δ B) :=
    fun _ hx => (Real.contDiffAt_sqrt (hδ.trans_le hx.1).ne').contDiffWithinAt
  obtain ⟨_,hL⟩ := hd.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  have hm : MapsTo q (uIcc 0 T) (Icc δ B) := fun s hs =>
    ⟨h _ hs,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB s hs)⟩
  exact hL.comp_absolutelyContinuousOnInterval hm hq

theorem divide {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hd : 0 < δ)
    (h : d ≤ 2 * (a * e^2 + b * e)) :
    d / (2 * Real.sqrt (e^2 + δ)) ≤ b + a * Real.sqrt (e^2 + δ) := by
  have hs : 0 < Real.sqrt (e^2 + δ) := Real.sqrt_pos.mpr (by positivity)
  have hh : e ≤ Real.sqrt (e^2 + δ) := (Real.le_sqrt he (by positivity)).mpr (by linarith)
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (e^2 + δ))]
  have hm := mul_le_mul_of_nonneg_left hh hb
  have he' := mul_le_mul_of_nonneg_left (show e^2 ≤ (Real.sqrt (e^2 + δ))^2 by
    rw [Real.sq_sqrt (by positivity)]; linarith) ha
  linarith only [h,hm,he']

def regular (p : ℝ → ℝ) (c δ t : ℝ) := c^2 + δ + ∫ r in (0:ℝ)..t, p r

theorem root_increment (hT : 0 ≤ T) (hδ : 0 < δ)
    (hp : IntegrableOn p (Icc 0 T)) (hm : IntegrableOn M (Icc 0 T))
    (hr : IntegrableOn R (Icc 0 T)) (hm' : ∀ᵐ s ∂τ, 0 ≤ M s) (hr' : ∀ᵐ s ∂τ, 0 ≤ R s)
    (hq : ∀ t ∈ Icc 0 T, 0 ≤ q t)
    (he : ∀ t ∈ Icc 0 T, q t ^ 2 = c^2 + ∫ r in (0:ℝ)..t, p r)
    (hb : ∀ᵐ s ∂τ, p s ≤ 2 * (M s * q s^2 + R s * q s)) :
    Real.sqrt (q T^2 + δ) - Real.sqrt (c^2 + δ) ≤
      (∫ s in (0:ℝ)..T, R s) + ∫ s in (0:ℝ)..T, M s * Real.sqrt (q s^2 + δ) := by
  let g := regular p c δ
  have hg (s : ℝ) (hs : s ∈ Icc 0 T) : g s = q s^2 + δ := by
    rw [he s hs]
    unfold g regular
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hp
  have hga : AbsolutelyContinuousOnInterval g 0 T :=
    ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hroot := sqrt_ac hga hδ (by
    rw [uIcc_of_le hT]
    exact fun s hs => by rw [hg _ hs]; exact le_add_of_nonneg_left (sq_nonneg _))
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr
  have hc := hroot.continuousOn
  rw [uIcc_of_le hT] at hc
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (hm.mul_continuousOn hc isCompact_Icc)
  have hle : (deriv (fun s => Real.sqrt (g s))) ≤ᵐ[τ]
      (fun s => R s + M s * Real.sqrt (g s)) := by
    filter_upwards [hm',hr',hb,ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral] with s hm₁ hr₁ hb₁ hs hd
    have hs' : s ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
    have hdg : HasDerivAt g (p s) s := (hd hs' 0 left_mem_uIcc).const_add _
    have hh : 0 < g s := by rw [hg _ hs]; positivity
    rw [(hdg.sqrt hh.ne').deriv,hg _ hs]
    exact divide hm₁ hr₁ (hq _ hs) hδ hb₁
  have hw := intervalIntegral.integral_mono_ae_restrict hT hroot.intervalIntegrable_deriv
    (h₁.add h₂) hle
  rw [hroot.integral_deriv_eq_sub,intervalIntegral.integral_add h₁ h₂,
    hg T (right_mem_Icc.mpr hT),show g 0 = c^2+δ by simp [g,regular]] at hw
  refine hw.trans_eq (congrArg (_ + ·) (intervalIntegral.integral_congr ?_))
  intro s hs
  rw [uIcc_of_le hT] at hs
  exact congrArg (fun a => M s * Real.sqrt a) (hg _ hs)

end SingleControl.JumpEnergy
