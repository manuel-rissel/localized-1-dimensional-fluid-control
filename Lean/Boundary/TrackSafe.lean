module
public import Boundary.CycleTrack
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Changing clocks along a switched cycle

The first pulse has increasing displacement from zero to 5/4. The two
return pulses run through the same clock at one fifth of the scale,
with reversed direction. These reparametrizations identify the whole
path after an entry, including its junctions and its terminal point.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Switched
open Set Spatial Characteristics

theorem travel_zero : travel 0 = 0 :=
  displacement_left Profiles.ρ_support.subset le_rfl

theorem travel_one : travel 1 = 5/4 :=
  displacement_right Profiles.ρ_support.subset Profiles.ρ_mass le_rfl

theorem travel_continuous : Continuous travel :=
  (displacement_smooth Profiles.ρ_smooth).continuous

theorem travel_strict : StrictMonoOn travel (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) travel_continuous.continuousOn ?_
  intro r hr
  rw [interior_Icc] at hr
  unfold travel
  rw [(displacement_derivative Profiles.ρ_smooth.continuous r).deriv]
  exact mul_pos (by norm_num) (Profiles.ρ_pos r hr)

theorem travel_range : MapsTo travel (Icc 0 1) (Icc 0 (5/4)) := by
  intro r hr
  have hm := travel_strict.monotoneOn
  exact ⟨travel_zero.ge.trans (hm (left_mem_Icc.mpr zero_le_one) hr hr.1),
    (hm hr (right_mem_Icc.mpr zero_le_one) hr.2).trans travel_one.le⟩

theorem travel_surj : SurjOn travel (Ioo 0 1) (Ioo 0 (5/4)) := by
  intro s hs
  apply intermediate_value_Ioo zero_le_one travel_continuous.continuousOn
  rwa [travel_zero,travel_one]

variable {X Y : Plane → Plane} {A d : ℝ} {p : Pair X Y A} {γ : ℝ → Plane}

namespace CycleTrack

private theorem leg₁ (h : CycleTrack p d γ) {r t : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (p.path d (travel r) (γ r)).u (d*(travel t-travel r)) = γ t := by
  change p.α.move _ (γ r) = γ t
  rw [h.first r hr,h.first t ht,← p.α.add,show d*(travel t-travel r)+d*travel r =
    d*travel t by ring]

private theorem leg₂ (h : CycleTrack p d γ) {r t : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (p.path d (travel r) (γ r)).v (d/5*travel t) = γ (1+t) := by
  have hj := h.leg₁ hr (right_mem_Icc.mpr zero_le_one)
  rw [travel_one] at hj
  change p.β.move (-(d/5*travel t)) ((p.path d (travel r) (γ r)).u (d*(5/4-travel r))) = _
  rw [hj,h.second t ht,neg_mul]

private theorem leg₃ (h : CycleTrack p d γ) {r t : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (p.path d (travel r) (γ r)).w (d/5*travel t) = γ (2+t) := by
  have hj := h.leg₂ hr (right_mem_Icc.mpr zero_le_one)
  rw [travel_one,show d/5*(5/4) = d/4 by ring,one_add_one_eq_two] at hj
  change p.α.move (-(d/5*travel t)) ((p.path d (travel r) (γ r)).v (d/4)) = _
  rw [hj,h.third t ht,neg_mul]

theorem finish_from (h : CycleTrack p d γ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    γ 3 = (p.path d (travel r) (γ r)).finish := by
  have hj := h.leg₃ hr (right_mem_Icc.mpr zero_le_one)
  rw [travel_one,show d/5*(5/4) = d/4 by ring,show (2:ℝ)+1 = 3 by norm_num] at hj
  exact hj.symm

theorem finish (h : CycleTrack p d γ) : γ 3 = p.F d (γ 0) := by
  have hj := h.finish_from (left_mem_Icc.mpr zero_le_one)
  rw [travel_zero] at hj
  exact hj

theorem last_of_landing (h : CycleTrack p d γ) (_hd : 0 < d)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) {z : Plane}
    (he : (p.path d (travel r) z).finish = γ 3) : γ r = z :=
  (p.α.move (d*(5/4-travel r))).injective ((p.β.move (-(d/4))).injective
    ((p.α.move (-(d/4))).injective ((h.finish_from hr).symm.trans he.symm)))

private theorem first_times (hd : 0 < d) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    (fun t => d*(travel t-travel r)) '' Ioc r 1 = Ioc 0 (d*(5/4-travel r)) := by
  have hc : Continuous (fun t => d*(travel t-travel r)) :=
    continuous_const.mul (travel_continuous.sub continuous_const)
  have hm : StrictMonoOn (fun t => d*(travel t-travel r)) (Icc r 1) := by
    intro t ht s hs hts
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (travel_strict
      ⟨hr.1.trans ht.1,ht.2⟩ ⟨hr.1.trans hs.1,hs.2⟩ hts) _) hd
  rw [hc.continuousOn.image_Ioc_of_strictMonoOn hr.2.le hm]
  simp only [sub_self,mul_zero,travel_one]

private theorem return_times (hd : 0 < d) :
    (fun t => d/5*travel t) '' Icc 0 1 = Icc 0 (d/4) := by
  have hc : Continuous (fun t => d/5*travel t) := continuous_const.mul travel_continuous
  have hm : MonotoneOn (fun t => d/5*travel t) (Icc 0 1) := by
    intro t ht s hs hts
    exact mul_le_mul_of_nonneg_left (travel_strict.monotoneOn ht hs hts) (by positivity)
  rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one hm]
  simp only [travel_zero,travel_one,mul_zero,show d/5*(5/4) = d/4 by ring]

/-- The entrance itself is excluded. Every subsequent point of the
three stages is required to lie in the open fluid. -/
theorem safe_iff (h : CycleTrack p d γ) (hd : 0 < d) {r : ℝ}
    (hr : r ∈ Ico (0:ℝ) 1) (Ω : Set Plane) :
    p.safe Ω d (travel r) (γ r) ↔ ∀ t ∈ Ioc r 3, γ t ∈ Ω := by
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.le⟩
  have hu {t : ℝ} (ht : t ∈ Ioc r 1) :=
    h.leg₁ hr' (show t ∈ Icc (0:ℝ) 1 from ⟨hr.1.trans ht.1.le,ht.2⟩)
  rw [Pair.safe,← first_times hd hr,← return_times hd]
  simp only [forall_mem_image]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩ t ⟨ht,ht'⟩
    by_cases h1 : t ≤ 1
    · rw [← hu ⟨ht,h1⟩]
      exact h₁ ⟨ht,h1⟩
    by_cases h2 : t ≤ 2
    · have hs : t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      have hm := h₂ hs
      rwa [h.leg₂ hr' hs,add_sub_cancel] at hm
    · have hs : t-2 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      have hm := h₃ hs
      rwa [h.leg₃ hr' hs,add_sub_cancel] at hm
  · intro hall
    refine ⟨?_,?_,?_⟩
    · intro t ht
      rw [hu ht]
      exact hall t ⟨ht.1,by linarith [ht.2]⟩
    · intro t ht
      rw [h.leg₂ hr' ht]
      exact hall _ ⟨by linarith [hr.2,ht.1],by linarith [ht.2]⟩
    · intro t ht
      rw [h.leg₃ hr' ht]
      exact hall _ ⟨by linarith [hr.2,ht.1],by linarith [ht.2]⟩

end CycleTrack
end LocalizedBoundary.Switched
