module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceShift
public import ControlFoundations.ForcedComparison

/-!
# Accumulated cost of an external force on arbitrary time slices

A single sequence of smooth forces is chosen for the entire time
interval. Every translated slice retains the approximation in the
energy norm and the high Sobolev norm. Its forcing cost converges to
the difference of two values of the same continuous primitive.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForceCost

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalForcedReference ForcedEvolution
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {T a b d C : ℝ} {r m : ℕ} {f : ℝ → L2} {F : ℕ → Family}

/-- The ordinary-volume norm contributes a factor of the period and
the velocity rescaling contributes the other factor. -/
def Q (m : ℕ) (f : ℝ → L2) (C t : ℝ) :=
  C * ((∫ s in (0:ℝ)..t, hsNorm (m-1) (f s)^2) / (period^2)^2)

theorem Q_zero (m : ℕ) (f : ℝ → L2) (C : ℝ) : Q m f C 0 = 0 := by simp [Q]

theorem Q_integral (m : ℕ) (f : ℝ → L2) (C : ℝ) (hd : 0 ≤ d) :
    Q m f C d = C * ((∫ s in Icc 0 d, hsNorm (m-1) (f s)^2) / (period^2)^2) := by
  rw [Q,intervalIntegral.integral_of_le hd,integral_Icc_eq_integral_Ioc]

theorem Q_sub (hf : MemL2Hs (m-1) T f) (C : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a+d ≤ T) :
    Q m f C (a+d) - Q m f C a = Q m (fun t => f (a+t)) C d := by
  have hi (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ T) :
      IntervalIntegrable (fun s => hsNorm (m-1) (f s)^2) volume 0 t := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (show IntegrableOn (fun s => hsNorm (m-1) (f s)^2) (Icc 0 T) volume from hf.2.2).mono_set (Icc_subset_Icc_right ht')
  have hab := le_add_of_nonneg_right hd (a := a)
  have he := intervalIntegral.integral_comp_add_left (a := 0) (b := d)
    (fun s => hsNorm (m-1) (f s)^2) a
  rw [add_zero] at he
  unfold Q
  rw [← mul_sub,← sub_div,intervalIntegral.integral_interval_sub_left (hi _ (ha.trans hab) hb)
    (hi _ ha (hab.trans hb)),← he]

theorem Q_sub_integral (hf : MemL2Hs (m-1) T f) (C : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a+d ≤ T) :
    Q m f C (a+d) - Q m f C a =
      C * ∫ t in Icc 0 d, (hsNorm (m-1) (f (a+t)) / period^2)^2 := by
  rw [Q_sub hf C ha hd hb,Q_integral _ _ _ hd]
  simp only [div_pow,integral_div]

theorem Q_mono (hf : MemL2Hs (m-1) T f) (hC : 0 ≤ C) :
    MonotoneOn (Q m f C) (Icc 0 T) := by
  intro a ha b hb hab
  have h := Q_sub_integral hf C ha.1 (sub_nonneg.mpr hab)
    (by rw [add_sub_cancel]; exact hb.2 : a + (b-a) ≤ T)
  rw [add_sub_cancel] at h
  rw [← sub_nonneg,h]
  exact mul_nonneg hC (integral_nonneg fun _ => sq_nonneg _)

theorem Q_continuous (hf : MemL2Hs (m-1) T f) (hT : 0 ≤ T) (C : ℝ) :
    ContinuousOn (Q m f C) (Icc 0 T) := by
  have hi : IntegrableOn (fun s => hsNorm (m-1) (f s)^2) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact hf.2.2
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hT] at hc
  exact continuousOn_const.mul (hc.div_const _)

theorem Q_small (hf : MemL2Hs (m-1) T f) (hT : 0 ≤ T) (C : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ, 0 ≤ a → b ≤ T → a ≤ b → b-a < δ → Q m f C b - Q m f C a < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (Q_continuous hf hT C)) ε hε
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb hab hd
  have h' := h b ⟨ha.trans hab,hb⟩ a ⟨ha,hab.trans hb⟩ (by
    rwa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)])
  rw [Real.dist_eq] at h'
  exact (le_abs_self _).trans_lt h'

/-- These data persist on every translated subinterval. No support
condition at the new endpoints is needed. -/
structure Approx (m : ℕ) (T : ℝ) (f : ℝ → L2) (F : ℕ → Family) : Prop where
  data : MemL2Hs (m-1) T f
  errors : ∀ n, MemL2Hs (m-1) T (fun t => physical (field (F n) t) - f t)
  sobolev : Tendsto (fun n => ∫ t in Icc 0 T,
    hsNorm (m-1) (physical (field (F n) t) - f t)^2) atTop (𝓝 0)
  energy : Tendsto (fun n => ∫ t in Icc 0 T, ‖physical (field (F n) t) - f t‖^2) atTop (𝓝 0)

theorem approximation (hf : PrescribedForce r T f) : ∃ F, Approx (max 2 r) T f F := by
  obtain ⟨F,hF,hs,he⟩ := ForceDensity.prescribed_sequence hf
  exact ⟨F,hf.1,fun n => (hF n).2.2.2,hs,he⟩

theorem Approx.cauchy (h : Approx m T f F) : ForceCauchy m T F :=
  (ForceDensity.normalized_bounds h.data F h.sobolev).1

theorem Approx.bounded (h : Approx m T f F) :
    ∃ B : ℝ, ∀ n, (∫ s in Icc 0 T, ‖realize (m-1) (field (F n) s)‖ ^ 2) ≤ B :=
  (ForceDensity.normalized_bounds h.data F h.sobolev).2

theorem Approx.memLp (h : Approx m T f F) : MemLp f 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp h.data
  apply hv.mono h.data.1
  filter_upwards [he] with t ht
  rw [← ht]
  exact PeriodRealSobolev.underlying_norm_le _ (Nat.cast_nonneg _) _

theorem Approx.shifted (h : Approx m T f F) (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a+d ≤ T) :
    Approx m d (fun t => f (a+t)) (fun n => shift a (F n)) := by
  refine ⟨shift_mem h.data ha hb,fun n => shift_mem (h.errors n) ha hb,?_,?_⟩
  · exact shift_tendsto (fun n => (h.errors n).2.2) (fun _ _ => sq_nonneg _) h.sobolev ha hd hb
  · have hi (n : ℕ) : IntegrableOn (fun t => ‖physical (field (F n) t) - f t‖^2) (Icc 0 T) := by
      obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp (h.errors n)
      apply (memLp_two_iff_integrable_sq_norm (h.errors n).1).mp
      apply hv.mono (h.errors n).1
      filter_upwards [he] with t ht
      rw [← ht]
      exact PeriodRealSobolev.underlying_norm_le _ (Nat.cast_nonneg _) _
    exact shift_tendsto hi (fun _ _ => sq_nonneg _) h.energy ha hd hb

theorem Approx.cost (h : Approx m T f F) (C : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => C * ∫ t in Icc 0 T, ‖realize (m-1) (field (F n) t)‖^2)
      atTop (𝓝 (Q m f C T)) := by
  rw [Q_integral m f C hT]
  exact (ForcedComparison.cost_limit _ h.data F h.sobolev).const_mul C

theorem Approx.shift_cost (h : Approx m T f F) (C : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a+d ≤ T) :
    Tendsto (fun n => C * ∫ t in Icc 0 d, ‖realize (m-1) (field (shift a (F n)) t)‖^2)
      atTop (𝓝 (Q m f C (a+d) - Q m f C a)) := by
  rw [Q_sub h.data C ha hd hb]
  exact (h.shifted ha hd hb).cost C hd

end ControlFoundations.ForceCost
