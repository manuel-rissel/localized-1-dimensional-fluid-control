module
public import SingleControl.Theorems.IntegratedCurlStrong
import Mathlib.Tactic.Positivity

/-! # A common positive restart with a uniform enstrophy budget -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν K T s a b t E R C : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω ν T y G}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem shifted_mem {s : ℝ} (hs : 0 ≤ s) (hf : MemLp F 2 τ) :
    MemLp (fun r => F (s+r)) 2 (volume.restrict (Icc 0 (T-s))) :=
  (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hs))).comp_measurePreserving
    (EnergyVelocity.restart_measure s T)

theorem shifted_cost (F : ℝ → H Ω) (hst : s ≤ T) :
    cost (fun r => F (s+r)) 0 (T-s) = cost F s T := by
  rw [cost_shift F s (sub_nonneg.mpr hst),add_zero,add_sub_cancel]

/-- The difference at the restart time is controlled by the initial
energy error, with the unchanged force error over the original interval. -/
theorem at_restart (dom : Domain Ω Γ) (hν : 0 < ν) (hs : 0 < s) (hst : s ≤ T)
    (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {y : H Ω} {G : ℝ → H Ω}, MemLp G 2 τ → ‖y‖^2 ≤ E → cost G 0 T ≤ R →
      ∀ (v : EnergyVelocity Ω ν T y G) {x : H Ω} {F : ℝ → H Ω}, MemLp F 2 τ →
      ∀ (u : EnergyVelocity Ω ν T x F) (w z : X Ω), val Ω w = u.U s → val Ω z = v.U s →
      ‖curl Ω w-curl Ω z‖^2 ≤ C * penalty x y F G T := by
  obtain ⟨C,hC,h⟩ := Smoothing.strong_endpoint dom hν hs hE hR
  refine ⟨C,hC,?_⟩
  intro y G hg hy hr v x F hf u w z hw hz
  obtain ⟨p,hp,_⟩ := u.restrict_time hst
  obtain ⟨q,hq,_⟩ := v.restrict_time hst
  have hμ : volume.restrict (Icc (0:ℝ) s) ≤ τ :=
    Measure.restrict_mono_set volume (Icc_subset_Icc_right hst)
  have hJ : Ioo (0:ℝ) s ⊆ Ioo 0 T := Ioo_subset_Ioo_right hst
  have hm := h (hg.mono_measure hμ) hy ((cost_mono hJ hg).trans hr)
    q (hf.mono_measure hμ) p w z (by rw [hp,hw]) (by rw [hq,hz])
  exact hm.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (cost_mono hJ (hf.sub hg))) hC)

/-- The curl path of each restart starts at the given continuous velocity. -/
theorem restarted_value (hst : s ≤ T)
    {r : EnergyVelocity Ω ν (T-s) (u.U s) (fun t => F (s+t))} (p : CurlPath r) :
    ∃ w : X Ω, val Ω w = u.U s ∧ curl Ω w = p.z 0 := by
  have ht := left_mem_Icc.mpr (sub_nonneg.mpr hst)
  obtain ⟨w,hw⟩ := p.strong 0 ht
  exact ⟨w,hw.trans r.initial,p.value 0 ht w hw⟩

/-- Restart at s and allow all later observation times. The same coefficient
works for the entire energy ball, even when the forces differ. -/
theorem after_restart (dom : Domain Ω Γ) (hν : 0 < ν) (hs : 0 < s) (hst : s < T)
    (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {y : H Ω} {G : ℝ → H Ω}, MemLp G 2 τ → ‖y‖^2 ≤ E → cost G 0 T ≤ R →
      ∀ (v : EnergyVelocity Ω ν T y G) {x : H Ω} {F : ℝ → H Ω}, MemLp F 2 τ →
      ∀ (u : EnergyVelocity Ω ν T x F)
        {r : EnergyVelocity Ω ν (T-s) (u.U s) (fun t => F (s+t))}
        {w : EnergyVelocity Ω ν (T-s) (v.U s) (fun t => G (s+t))}
        (p : CurlPath r) (q : CurlPath w) (t : ℝ), t ∈ Icc 0 (T-s) →
          ‖p.z t-q.z t‖^2 + ν * cost (p.G-q.G) 0 t ≤ C * penalty x y F G T := by
  let B := ((E + ν⁻¹ * Reset.curlConstant dom ^ 2 * R)/ν)/s + ν⁻¹ * R
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨L,hL,hl⟩ := at_restart dom hν hs hst.le hE hR
  obtain ⟨C,hC,h⟩ := strong dom hν (sub_pos.mpr hst) hB hR
  refine ⟨C*(L+1),by positivity,?_⟩
  intro y G hg hy hr v x F hf u r w p q t ht
  obtain ⟨j,hj,h₁⟩ := restarted_value (u := u) hst.le p
  obtain ⟨k,hk,h₂⟩ := restarted_value (u := v) hst.le q
  have hb := Smoothing.budget_at dom hν hs hst.le hg hy hr v hk
  have hd := hl hg hy hr v hf u j k hj hk
  rw [h₂] at hb
  rw [h₁,h₂] at hd
  have hJ : Ioo s T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hs.le
  have hq : cost (fun r => G (s+r)) 0 (T-s) ≤ R := by
    rw [shifted_cost G hst.le]
    exact (cost_mono hJ hg).trans hr
  have he := h (shifted_mem hs.le hg) hq q hb (shifted_mem hs.le hf) p t ht
  have hf' : cost ((fun r => F (s+r))-(fun r => G (s+r))) 0 (T-s) ≤ penalty x y F G T := by
    change cost (fun r => (F-G) (s+r)) 0 (T-s) ≤ _
    rw [shifted_cost _ hst.le]
    exact (cost_mono hJ (hf.sub hg)).trans (le_add_of_nonneg_left (sq_nonneg _))
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add hd hf') hC).trans_eq
    (by rw [mul_assoc C,add_mul,one_mul]))

end SingleControl.Theorems.IntegratedCurl
