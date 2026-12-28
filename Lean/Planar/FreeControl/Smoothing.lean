module

public import Planar.Multiple.Propagator
public import Boundary.FreeEvolution

/-! # Positive-time smoothing from arbitrary energy data -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Interior.Multiple
variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω

theorem shift (hf : MemLp F 2 τ) (hs : 0 ≤ s) (ht : t ≤ T) :
    MemLp (fun r => F (s+r)) 2 (volume.restrict (Icc (0:ℝ) (t-s))) :=
  (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc hs ht))).comp_measurePreserving
    (EnergyVelocity.restart_measure s t)

/-- Add a unit interval before the initial time. This allows the
positive-time smoothing estimate for a terminal subinterval to cover
the whole interval, even when the original starting time is zero. -/
theorem prepend (hf : MemLp F 2 τ) :
    ∃ G : ℝ → H Ω, MemLp G 2 (volume.restrict (Icc 0 (1+T))) ∧
      EqOn F (fun t => G ((1+T)-T+t)) (Icc 0 T) := by
  let G (r : ℝ) := if 1 ≤ r then F (r-1) else 0
  let A := (Icc (0:ℝ) T).indicator F
  have ha : MemLp A 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr hf
  have he : MemLp (fun r => A (r-1)) 2 volume :=
    ha.comp_measurePreserving (measurePreserving_sub_right volume 1)
  refine ⟨G,?_,?_⟩
  · apply (he.mono_measure Measure.restrict_le_self).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    by_cases h : 1 ≤ r
    · rw [show G r = F (r-1) from ite_eq_left h]
      exact indicator_of_mem (show r-1 ∈ Icc 0 T from ⟨sub_nonneg.mpr h,by linarith [hr.2]⟩) F
    rw [show G r = 0 from ite_eq_right h]
    exact indicator_of_notMem (show r-1 ∉ Icc 0 T from fun hh => h (sub_nonneg.mp hh.1)) F
  · intro t ht
    simp only [G,add_sub_cancel_right,add_sub_cancel_left,ite_eq_left (le_add_of_nonneg_right ht.1)]

theorem force_eq (he : EqOn F G (Icc 0 T)) (a : EnergyVelocity Ω ν T x F) :
    ∃ b : EnergyVelocity Ω ν T x G, b.U = a.U ∧ b.w = a.w := by
  refine ⟨{a with equation := ?_},rfl,rfl⟩
  intro K l t ht v
  rw [a.equation l t ht v]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  dsimp only
  rw [velocityRHS_apply,velocityRHS_apply,he (Icc_subset_Icc_right ht.2 hr)]

/-- The positive-time endpoint is a continuous map from H into V for
every force in L², with no lower bound on the length of the interval. -/
theorem smoothing (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) :
    ∃ A : C(Solenoidal Ω,X Ω), ∀ u : Solenoidal Ω,
      ∀ a : EnergyVelocity Ω ν T u.val F, val Ω (A u) = a.U T := by
  obtain ⟨G,hG,he⟩ := prepend hf
  have hΔ : 0 < T+1/2 := by linarith
  have hΔT : T+1/2 < 1+T := by linarith
  have hreg := dom.strong_evolution hν
  obtain ⟨S,hS⟩ := dom.terminal_values hν hreg hΔT hG
  have hst := Free.stability_of_curl dom hν hΔT hG
    (Free.half_curl dom hν hreg hΔT hG hS)
    (Free.short_curl dom hν hreg hΔ hΔT hG hS)
  have h : T ∈ Ioo (0:ℝ) (T+1/2) := ⟨hT,by linarith⟩
  refine ⟨⟨S T,hst.continuous dom.curl_bijective h⟩,?_⟩
  intro u a
  obtain ⟨b,hb,_⟩ := force_eq he a
  exact (hS T h u b).trans (congrFun hb T)

theorem lemma_3_2_i (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ∃ A : C(Solenoidal Ω,X Ω), ∀ u : Solenoidal Ω,
      (∃ a : EnergyVelocity Ω ν (t-s) u.val (fun r => F (s+r)), val Ω (A u) = a.U (t-s)) ∧
      ∀ a : EnergyVelocity Ω ν (t-s) u.val (fun r => F (s+r)), val Ω (A u) = a.U (t-s) := by
  obtain ⟨A,hA⟩ := smoothing dom hν (sub_pos.mpr hst) (shift hf hs ht)
  refine ⟨A,fun u => ⟨?_,hA u⟩⟩
  obtain ⟨a⟩ := dom.exists_energy_velocity (sub_pos.mpr hst) hν u.val u.property _ (shift hf hs ht)
  exact ⟨a,hA u a⟩

end Planar.FreeControl
