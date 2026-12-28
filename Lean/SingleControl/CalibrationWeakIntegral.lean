module
public import SingleControl.CalibrationSlotVariation
public import SingleControl.PulsePrefix
public import SingleControl.PulseDualLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Weak convergence of the cumulative curl tests -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 800000

variable {Γ A : Set Plane} {T a b t x y j h τ V C : ℝ} {u g : ℝ → ℝ}
  {n : ℕ} {p : Fin n → Slot} {v : Fin n → ℝ}

variable {w : Cone.Rough.V (interior A) T} {d : Scalar (interior A)}

def timeTest (T a b t : ℝ) (d : Scalar (interior A)) : Lp (Scalar (interior A)) 2 (time T) :=
  ((memLp_const d).indicator (measurableSet_Ioc.inter measurableSet_Iic)).toLp
    ((Ioc a b ∩ Iic t).indicator (fun _ => d))

theorem timeTest_eq (T a b t : ℝ) (d : Scalar (interior A)) :
    ⇑(timeTest T a b t d) =ᵐ[time T] (Ioc a b ∩ Iic t).indicator (fun _ => d) :=
  MemLp.coeFn_toLp _

private theorem test_eq {r : ℝ} {S : Set ℝ} {u v d : Scalar (interior A)}
    {f : ℝ → Scalar (interior A)}
    (hu : u = S.indicator (fun _ => d) r) (hv : v = f r) :
    ⟪u,v⟫_ℝ = S.indicator (fun x => ⟪f x,d⟫_ℝ) r := by
  rw [hu,hv]
  by_cases h : r ∈ S <;> simp [h,real_inner_comm]

theorem timeTest_integral (ha : 0 ≤ a) (hb : b ≤ T) (t : ℝ)
    (w : Cone.Rough.V (interior A) T) (d : Scalar (interior A)) :
    ⟪timeTest T a b t d,(curl (interior A)).compLpL 2 (time T) w⟫_ℝ = integrated a b t w d := by
  have hs : Ioc a b ∩ Iic t ⊆ Icc 0 T :=
    inter_subset_left.trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb))
  rw [L2.inner_def,integrated]
  unfold time
  rw [← inter_eq_self_of_subset_right hs,← setIntegral_indicator
    (measurableSet_Ioc.inter measurableSet_Iic)]
  refine integral_congr_ae ?_
  filter_upwards [timeTest_eq T a b t d,(curl (interior A)).coeFn_compLpL w] with r hr hc
  exact test_eq (f := fun x => curl (interior A) (w x)) hr hc

theorem integrated_weak {u : ℕ → Cone.Rough.V (interior A) T}
    (hw : WeakGraph u w) (ha : 0 ≤ a) (hb : b ≤ T) (t : ℝ) (d : Scalar (interior A)) :
    Tendsto (fun n => integrated a b t (u n) d) atTop (𝓝 (integrated a b t w d)) := by
  simp only [← timeTest_integral ha hb]
  exact hw ((innerSL ℝ (timeTest T a b t d)).comp ((curl (interior A)).compLpL 2 (time T)))

theorem curl_integrable (w : Cone.Rough.V (interior A) T) (d : Scalar (interior A)) :
    IntegrableOn (fun r => ⟪curl (interior A) (w r),d⟫_ℝ) (Icc 0 T) :=
  (((curl (interior A)).comp_memLp' (Lp.memLp w)).integrable (by norm_num)).inner_const _

theorem integrated_bound (ha : 0 ≤ a) (hb : b ≤ T) (t : ℝ)
    (w : Cone.Rough.V (interior A) T) (d e : Scalar (interior A)) :
    |integrated a b t w d - integrated a b t w e| ≤
      (∫ r in Ioc a b ∩ Iic t, ‖curl (interior A) (w r)‖) * ‖d-e‖ := by
  have hs : Ioc a b ∩ Iic t ⊆ Icc 0 T :=
    inter_subset_left.trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb))
  rw [integrated,integrated,← integral_sub ((curl_integrable w d).mono_set hs)
    ((curl_integrable w e).mono_set hs),← integral_mul_const,← Real.norm_eq_abs]
  have hi : IntegrableOn (fun r => curl (interior A) (w r)) (Icc 0 T) :=
    ((curl (interior A)).comp_memLp' (Lp.memLp w)).integrable (by norm_num)
  refine norm_integral_le_of_norm_le ((hi.mono_set hs).norm.mul_const _) ?_
  exact Eventually.of_forall fun r => by rw [← inner_sub_right]; exact norm_inner_le_norm _ _

end SingleControl.Calibration
