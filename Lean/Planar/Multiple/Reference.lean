module

public import Planar.Multiple.Moving

/-! # Stability with a moving restart and a fixed reference solution -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Passage
open Seed (Advance)
variable {s t r : ℝ} {v u z : X Ω} {a : EnergyVelocity Ω ν T (val Ω v) F}

/-- A restart of the reference solution, with the vorticity identified
pointwise on the new interval. -/
theorem reference (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (p : CurlPath a) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ∃ b : EnergyVelocity Ω ν (t-s)
      (val Ω (reconstruction dom.curl_bijective (p.z s))) (fun r => F (s+r)),
    ∃ q : CurlPath b, ∀ r ∈ Icc (0:ℝ) (t-s), q.z r = p.z (s+r) := by
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
  obtain ⟨d,hd,_⟩ := a.restart dom hf hs'
  obtain ⟨b,hb,_⟩ := d.restrict_time (show t-s ≤ T-s by linarith)
  have he := p.recover dom s hs'
  have h : ∃ b : EnergyVelocity Ω ν (t-s)
      (val Ω (reconstruction dom.curl_bijective (p.z s))) (fun r => F (s+r)),
      b.U = (fun r => a.U (s+r)) := by
    rw [he]
    exact ⟨b,hb.trans hd⟩
  obtain ⟨b,hb⟩ := h
  obtain ⟨q⟩ := dom.strong_evolution hν _ (sub_pos.mpr hst) _ _
    (shift_force hs hst.le ht hf) b
  refine ⟨b,q,?_⟩
  intro r hr
  have hr' : s+r ∈ Icc (0:ℝ) T := ⟨add_nonneg hs hr.1,by linarith [hr.2]⟩
  obtain ⟨x,hx⟩ := p.strong _ hr'
  exact (q.value r hr x (hx.trans (congrFun hb r).symm)).symm.trans (p.value _ hr' x hx)

private theorem total (dom : Domain Ω Γ) (ν k : ℝ) {p : ℝ → Scalar Ω}
    (hp : MemLp (fun t => (scalarFour (p t))^2) 2 τ)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) {q : ℝ → Scalar Ω}
    (he : ∀ r ∈ Icc (0:ℝ) (t-s), q r = p (s+r)) :
    (∫ r in Icc 0 (t-s), multiplier dom ν k (q r)) ≤
      ∫ r in Icc 0 T, multiplier dom ν k (p r) := by
  let f := fun r => multiplier dom ν k (p r)
  have hf : IntegrableOn f (Icc 0 T) := (hp.integrable (by norm_num)).const_mul _
  have h := setIntegral_mono_set hf
    (Eventually.of_forall fun r => multiplier_nonneg dom ν k (p r))
    (Eventually.of_forall (Icc_subset_Icc hs ht))
  refine le_trans (le_of_eq ?_) h
  have hi : (∫ r in Icc (0:ℝ) (t-s), f (s+r)) = ∫ r in Icc s t, f r := by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hst.le),
      ← intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_comp_add_left f s,
      add_zero,add_sub_cancel]
  refine Eq.trans ?_ hi
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  exact congrArg (multiplier dom ν k) (he r hr)

/-- One bound works on every subinterval of a fixed free solution.
Only the reference vorticity enters its multiplier. -/
theorem reference_bound (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (p : CurlPath a) :
    ∃ C : ℝ, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ∀ u z : X Ω, Advance ν F s t u z →
      dist (curl Ω z) (p.z t)^2 ≤ C * dist (curl Ω u) (p.z s)^2 := by
  obtain ⟨k,⟨l⟩⟩ := dom.velocity_interpolation
  refine ⟨Real.exp (∫ r in Icc 0 T, multiplier dom ν k (p.z r)),?_⟩
  rintro s t hs hst ht u z ⟨c,hz⟩
  obtain ⟨b,q,he⟩ := reference dom hν hf p hs hst ht
  have hg := shift_force hs hst.le ht hf
  obtain ⟨P⟩ := dom.strong_evolution hν _ (sub_pos.mpr hst) _ _ hg c
  have hd : t-s ∈ Icc (0:ℝ) (t-s) := ⟨sub_nonneg.mpr hst.le,le_rfl⟩
  have hc := explicit_bound dom hν hg q l hg P _ hd
  rw [← P.value _ hd z hz, he _ hd,add_sub_cancel,curl_reconstruction] at hc
  simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero,mul_zero,add_zero] at hc
  rw [dist_eq_norm,dist_eq_norm]
  exact hc.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (total dom _ _ p.four_memLp hs hst ht he)) (sq_nonneg _))

end Planar.Interior.Multiple
