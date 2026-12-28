module

public import SingleControl.PulseLedgerBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform kinetic and sample bounds for the pulse train
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {T M K h γ β C : ℝ}
  {B : V Ω T →L[ℝ] Load Ω T} {R : ι → ℝ → H Ω} {u : V Ω T}
  {l : VelocityInterpolation Ω K} {F : Load Ω T} {U : ℝ → H Ω}
  {d : ι → H Ω} {S : ι → ℝ} {dom : Domain Ω Γ}

namespace Kinetic
theorem curl_integral (u : V Ω T) :
    (∫ r in Ioc 0 T, ‖curl Ω (u r)‖^2) = ‖(curl Ω).compLpL 2 (time T) u‖^2 := by
  rw [← integral_Icc_eq_integral_Ioc,Lp.norm_sq_eq_integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [(curl Ω).coeFn_compLpL u] with r hr
  rw [hr]

theorem uniform (dom : Domain Ω Γ) (hT : 0 ≤ T) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hc : 0 ≤ C) (M X : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (p : ι → Slot) (S : ι → ℝ)
      (K : ℝ) (l : VelocityInterpolation Ω K) (B : V Ω T →L[ℝ] Load Ω T)
      (F : Load Ω T) (u : V Ω T) (R : ι → ℝ → H Ω)
      (U : ℝ → H Ω) (d : ι → H Ω), Kinetic γ h β C p S l B F u R U d →
      Bounded B M → ‖U 0‖ ≤ X → ‖F‖ ≤ X →
      (∀ t ∈ Icc 0 T, ‖U t‖ ≤ √L) ∧ ‖(curl Ω).compLpL 2 (time T) u‖ ≤ √L ∧
      (∑ i, h*(1+S i)^2) ≤ β*(T/γ+L) := by
  obtain ⟨L,hL,hl⟩ := History.uniform_energy hT hγ hβ (factor_nn dom M C X hc)
  refine ⟨L,hL,?_⟩
  filter_upwards [hl] with h hh
  intro ι _ p S K l B F u R U d a hb hx hf
  let E := energy dom M p F u R U d
  let Z := fun r => ‖curl Ω (u r)‖^2
  have hi : IntegrableOn Z (Ioc 0 T) :=
    (((curl Ω).comp_memLp' (Lp.memLp u)).mono_measure
      (Measure.restrict_mono_set volume Ioc_subset_Icc_self)).integrable_norm_pow (by norm_num)
  have hz (r : ℝ) (_ : r ∈ Ioc 0 T) : 0 ≤ Z r := sq_nonneg _
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ r in Ioc 0 t, Z r) ≤ E t :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (a.controls dom hb t ht)
  have hu := hh ι E Z (a.en_mono dom M) (fun t _ => en_nonneg dom M t) hi hz he
    (fun t ht => a.inequality dom hb ht hx hf)
  have ht := right_mem_Icc.mpr hT
  have ha := (he T ht).trans (hu T ht)
  refine ⟨fun t h => (Real.le_sqrt (norm_nonneg _) hL).mpr
    ((a.point dom hb t h).trans (hu t h)),?_,?_⟩
  · exact (Real.le_sqrt (norm_nonneg _) hL).mpr ((curl_integral u).symm.trans_le ha)
  · exact a.schedule.samples (E := fun _ => L) hT hβ hi hz ha (fun i _ => a.sample i)

end Kinetic
end SingleControl.Pulse.Cartesian
