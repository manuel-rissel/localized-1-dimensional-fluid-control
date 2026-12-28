module

public import SingleControl.PulseDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Right limits of the heat potential at its initial time

At a positive depth the similarity variable tends to infinity. At the wall,
the quotient of the displacement by the square root of time extends
continuously by zero, since the trajectory is differentiable. This yields the
nonzero diagonal coefficient in the Volterra equation for the pulse density.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Heat.Drift
open Set MeasureTheory Filter Topology Real

variable (P : Drift)

lemma wallX (s : ℝ) : ContinuousAt (fun t => X (t-s) (P.W t s 0)) s := by
  have he : (fun t => X (t-s) (P.W t s 0)) =
      fun t => dslope P.p s t * (√(t-s) / 2) := by
    funext t
    by_cases h : s < t
    · rw [dslope_of_ne P.p h.ne',slope_def_field,X,W,zero_add]
      have hp := sub_pos.mpr h
      have hq := sqrt_pos.mpr hp
      field_simp
      rw [sq_sqrt hp.le]
    · simp [X,sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
  rw [he]
  exact (continuousAt_dslope_same.mpr (P.dp s).differentiableAt).mul (by fun_prop)

lemma wallT {s t : ℝ} : ContinuousOn (fun v => P.T v s 0) (Icc s t) := by
  intro v hv
  rcases hv.1.eq_or_lt with he|hl
  · subst v
    have hx := P.wallX s
    have hF := contTail.continuousAt.comp hx
    have hQ := contQ.continuousAt.comp hx
    have hw : ContinuousAt (fun v => P.W v s 0) s := by unfold W; fun_prop
    exact (hF.add (P.ca.continuousAt.mul ((hw.mul hF).sub
      ((show ContinuousAt (fun v => √(v-s)) s by fun_prop).mul hQ)))).continuousWithinAt
  · exact (P.Tt hl).continuousAt.continuousWithinAt

lemma intD {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (∫ v in s..t, P.D v s) = P.T t s 0 - tail 0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun v => P.T v s 0) hst P.wallT (fun _ hv => P.Tt hv.1)
    (P.singular.slice hs hst ht)
  simpa only [show P.T s s 0 = tail 0 by simp [T,Y,Z,J,F,X,W]] using he

lemma limitR (s z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun v => P.R v s z) (𝓝[>] s) (𝓝 0) := by
  have hw : Tendsto (fun v => P.W v s z) (𝓝[>] s) (𝓝 z) := by
    have hc : Continuous (fun v => P.W v s z) := by unfold W; fun_prop
    simpa [W] using hc.continuousWithinAt (s := Ioi s) (x := s) |>.tendsto
  have hu : Tendsto (fun v => v-s) (𝓝[>] s) (𝓝 0) := by
    simpa using (show Tendsto (fun v => v) (𝓝[>] s) (𝓝 s) from nhdsWithin_le_nhds).sub_const s
  have hs : Tendsto (fun v => √(v-s)) (𝓝[>] s) (𝓝 0) := by simpa using hu.sqrt
  have hq : Tendsto (fun v => √(v-s) * Q (X (v-s) (P.W v s z))) (𝓝[>] s) (𝓝 0) :=
    hs.zero_mul_isBoundedUnder_le ⟨1,eventually_map.mpr (.of_forall fun v => by
      simpa using Q_le (X (v-s) (P.W v s z)))⟩
  have hf : ∃ k : ℝ, z*k = 0 ∧ Tendsto (fun v => P.Y v s z) (𝓝[>] s) (𝓝 k) := by
    rcases hz.eq_or_lt with he|hp
    · subst z
      refine ⟨tail 0,zero_mul _,?_⟩
      have hx : Tendsto (fun v => X (v-s) (P.W v s 0)) (𝓝[>] s) (𝓝 0) := by
        simpa [X] using (P.wallX s).continuousWithinAt (s := Ioi s) |>.tendsto
      exact contTail.continuousAt.tendsto.comp hx
    · refine ⟨0,mul_zero _,?_⟩
      have hq' : Tendsto (fun v => 2 * √(v-s)) (𝓝[>] s) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hs.const_mul 2,?_⟩
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact mul_pos (by norm_num) (sqrt_pos.mpr (sub_pos.mpr hv))
      have hx : Tendsto (fun v => X (v-s) (P.W v s z)) (𝓝[>] s) atTop := by
        simp only [X,div_eq_mul_inv]
        exact hw.pos_mul_atTop hp hq'.inv_tendsto_nhdsGT_zero
      exact tendsto_integral_Ioi_zero hx
  obtain ⟨k,hk,hf'⟩ := hf
  have hj : Tendsto (fun v => P.Z v s z) (𝓝[>] s) (𝓝 0) := by
    simpa only [Z,J,Y,hk,sub_zero] using (hw.mul hf').sub hq
  simpa only [R,G,Z,Y,zero_mul,mul_zero,add_zero] using (hu.mul hf').add ((hw.div_const 2).mul hj)

lemma intT {s t : ℝ} (hst : s < t) {z : ℝ} (hz : 0 ≤ z)
    (hi : IntervalIntegrable (fun v => P.T v s z) volume s t) :
    (∫ v in s..t, P.T v s z) = P.R t s z := by
  let f := fun v => if s < v then P.R v s z else 0
  have hd (v : ℝ) (hv : s < v) : HasDerivAt f (P.T v s z) v := by
    refine (P.Rt hv z).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hv] with u hu
    exact ite_eq_left hu
  have hc : ContinuousOn f (Icc s t) := by
    intro v hv
    rcases hv.1.eq_or_lt with he|hl
    · subst v
      refine ContinuousWithinAt.mono (s := Icc s t) (t := Ici s) ?_ Icc_subset_Ici_self
      rw [← Ioi_insert,continuousWithinAt_insert_self]
      unfold ContinuousWithinAt
      rw [show f s = 0 from ite_eq_right (lt_irrefl s)]
      refine (P.limitR s z hz).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (ite_eq_left hu).symm
    · exact (hd v hl).continuousAt.continuousWithinAt
  simpa [f,hst] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hc
    (fun v hv => hd v hv.1) hi

end SingleControl.Pulse.Heat.Drift
