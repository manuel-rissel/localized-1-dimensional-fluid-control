module

public import Planar.Linearised.Kernel

/-! # The Volterra series in both directions of time

The factorial estimate uses the actual unoriented interval from s to t.
In particular the forcing estimate only involves the source between
these times, even for a solution defined on the whole square.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Kernel
open Set Filter MeasureTheory
open scoped Interval Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {S : ℝ} (K : Kernel S E)
local notation "I" => Time S
local notation "Path" => C(I × I,E)
set_option maxHeartbeats 1300000

omit [CompleteSpace E] in
/-- A bound for a single simplex, including t < s. -/
theorem iterate_le (u : Path) (s t : I) {B : ℝ}
    (hb : ∀ r : I, (r:ℝ) ∈ uIcc (s:ℝ) t → ‖u (s,r)‖ ≤ B) (n : ℕ) :
    ‖(K.step^[n] u) (s,t)‖ ≤ (K.bound * |(t:ℝ)-s|)^n / n.factorial * B := by
  induction n generalizing t with
  | zero => simpa using hb t right_mem_uIcc
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ‖∫ r in (s:ℝ)..(t:ℝ), K.action (K.step^[n] u) (s,t) r‖ ≤ _
    calc
      _ = ‖∫ r in Ι (s:ℝ) (t:ℝ), K.action (K.step^[n] u) (s,t) r‖ :=
        intervalIntegral.norm_intervalIntegral_eq _ _ _ _
      _ ≤ ∫ r in Ι (s:ℝ) (t:ℝ),
          (K.bound ^ (n+1) / n.factorial * B) * |r-(s:ℝ)| ^ n := by
        apply MeasureTheory.norm_integral_le_of_norm_le
          (Continuous.integrableOn_uIoc (by fun_prop))
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        have hclip := K.between s t (uIoc_subset_uIcc hr)
        have ht : (K.clip r : ℝ) ∈ uIcc (s:ℝ) t := hclip.symm ▸ uIoc_subset_uIcc hr
        have h := ih (K.clip r) (fun z hz => hb z
          (uIcc_subset_uIcc (left_mem_uIcc) ht hz))
        rw [hclip] at h
        exact (K.action_le _ _ _).trans ((mul_le_mul_of_nonneg_left h K.nonneg).trans_eq
          (by rw [pow_succ]; ring))
      _ = _ := by
        rw [integral_const_mul,integral_pow_abs_sub_uIoc,Nat.factorial_succ,
          Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow]
        field_simp

theorem series_summable (u : Path) : Summable (fun n : ℕ => K.step^[n] u) := by
  have hk := K.nonneg
  have hS := K.time
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (K.bound*S)).mul_right ‖u‖)
  intro n
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  rintro ⟨s,t⟩
  refine (K.iterate_le u s t (fun _ _ => u.norm_coe_le_norm _) n).trans ?_
  gcongr
  exact length_le s t

def solve (u : Path) : Path := ∑' n : ℕ, K.step^[n] u

theorem solve_eq (u : Path) : K.solve u = u + K.step (K.solve u) := by
  unfold solve
  rw [K.step.map_tsum (K.series_summable u)]
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using
    (K.series_summable u).tsum_eq_zero_add

theorem solve_bound (u : Path) (s t : I) {B : ℝ}
    (hb : ∀ r : I, (r:ℝ) ∈ uIcc (s:ℝ) t → ‖u (s,r)‖ ≤ B) :
    ‖K.solve u (s,t)‖ ≤ Real.exp (K.bound * |(t:ℝ)-s|) * B := by
  have hs : HasSum (fun n : ℕ => (K.bound * |(t:ℝ)-s|)^n / n.factorial)
      (Real.exp (K.bound * |(t:ℝ)-s|)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  change ‖ContinuousMap.evalCLM ℝ (M := E) (s,t) (K.solve u)‖ ≤ _
  rw [solve,(ContinuousMap.evalCLM ℝ (M := E) (s,t)).map_tsum (K.series_summable u)]
  exact tsum_of_norm_bounded (hs.mul_right B) (K.iterate_le u s t hb)

/-- Uniqueness on one time slice, even when the other slices of the
two paths are unrelated. -/
theorem unique_at (u v : Path) (s : I)
    (h : ∀ t : I, u (s,t) - v (s,t) = K.step (u-v) (s,t)) (t : I) :
    u (s,t) = v (s,t) := by
  have he (n : ℕ) : ∀ r : I, K.step^[n] (u-v) (s,r) = (u-v) (s,r) := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro r
      rw [Function.iterate_succ_apply',ContinuousMap.sub_apply,h]
      change (∫ a in (s:ℝ)..(r:ℝ), K.action (K.step^[n] (u-v)) (s,r) a) =
        ∫ a in (s:ℝ)..(r:ℝ), K.action (u-v) (s,r) a
      simp only [action,ih]
  have ht := (ContinuousMap.evalCLM ℝ (M := E) (s,t)).continuous.continuousAt.tendsto.comp
    (K.series_summable (u-v)).tendsto_atTop_zero
  have hzero : Tendsto (fun _ : ℕ => (u-v) (s,t)) atTop (𝓝 0) := by
    rw [map_zero] at ht
    exact ht.congr' (Eventually.of_forall fun n => he n t)
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hzero)

end Planar.Linearised.Kernel
