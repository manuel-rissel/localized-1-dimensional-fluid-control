module
public import SingleControl.ConeFirst
public import Mathlib.Tactic.FieldSimp

/-! # Uniform tails in moving coordinates -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Transition

variable {b : ℝ → ℝ} {r m A : ℝ}

def upper (b : ℝ → ℝ) (r A t z : ℝ) :=
  Real.exp (A + t - Cell.wallPosition b r t - z)

theorem upper_time (hb : Shape b) (r A t z : ℝ) :
    HasDerivAt (fun s => upper b r A s z) ((1-r*b t)*upper b r A t z) t := by
  have hc := hb.smooth.continuous
  have hp : HasDerivAt (primitive b) (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd := ((((hasDerivAt_id' t).const_add A).sub (hp.const_mul r)).sub_const z).exp
  convert! hd using 1
  exact mul_comm _ _

theorem upper_space (b : ℝ → ℝ) (r A t z : ℝ) :
    HasDerivAt (upper b r A t) (-upper b r A t z) z := by
  simpa [upper] using!
    (((hasDerivAt_id' z).const_sub (A+t-Cell.wallPosition b r t)).exp)

/-- The moving exponential supersolution is independent of the (possibly
very large) speed of the boundary. -/
theorem upper_bound (c : Cell b r) (hb : Shape b)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, |m * b t| ≤ upper b r A t 0)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |m * c.H t z| ≤ upper b r A t z := by
  have hn (s y : ℝ) : 0 ≤ upper b r A s y := (Real.exp_pos _).le
  have h (p : ℝ) (hp : |p| = |m|) : p * c.H t z ≤ upper b r A t z := by
    apply sub_nonpos.mp
    apply maximum_halfline
      (u := fun s y => p * c.H s y - upper b r A s y)
      (uz := fun s y => p * c.Hz s y - -upper b r A s y) _ _ _ _ _ _ ht hz
    · have hc : Continuous (primitive b) := intervalIntegral.continuous_primitive
        hb.smooth.continuous.intervalIntegrable 0
      apply (continuous_const.mul c.cont).sub
      change Continuous (fun p : ℝ × ℝ => upper b r A p.1 p.2)
      unfold upper Cell.wallPosition
      fun_prop
    · intro y hy
      rw [c.init y hy,mul_zero]
      exact sub_nonpos.mpr (hn _ _)
    · intro s hs
      rw [c.wall s hs]
      apply sub_nonpos.mpr
      refine (le_abs_self _).trans ?_
      simpa only [abs_mul,hp] using hw s hs
    · intro δ hδ
      have hlim : Tendsto (fun R : ℝ => |p| * (c.C * Real.exp (-R))) atTop (𝓝 0) := by
        simpa only [mul_zero,Function.comp_apply] using
          ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul c.C).const_mul |p|
      filter_upwards [hlim.eventually_lt_const hδ,eventually_ge_atTop (0:ℝ)]
        with R hR hR'
      intro s hs
      refine lt_of_le_of_lt ((sub_le_self _ (hn _ _)).trans ((le_abs_self _).trans ?_)) hR
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (c.decay s hs R hR').1 (abs_nonneg _)
    · exact fun s hs y hy => ((c.space _ (Ioo_subset_Icc_self hs) _ hy).const_mul p).sub
        (upper_space _ _ _ _ _)
    · intro s hs y hy hcrit
      refine ⟨_,_,((c.time s hs y hy).const_mul p).sub (upper_time hb r A s y),
        ((c.pde _ (Ioo_subset_Icc_self hs) _ hy).const_mul p).sub
          (upper_space b r A s y).neg,?_⟩
      linarith [congrArg (r * b s * ·) hcrit]
  exact abs_le.mpr ⟨by linarith [h (-m) (abs_neg m)],h m rfl⟩


/-- A bound on the wall position and the scaled data supplies the
uniform exponential envelope used throughout the pulse. -/
theorem tail (c : Cell b r) (hb : Shape b) {B U : ℝ}
    (hw : ∀ t ∈ Icc (0:ℝ) 1, Cell.wallPosition b r t ≤ U)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, |m*b t| ≤ B)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |m * c.H t z| ≤ Real.exp (B+U+1 - (Cell.wallPosition b r t+z)) := by
  have h' (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |m*b s| ≤ upper b r (B+U) s 0 := by
    refine (hu _ hs).trans ?_
    exact (show B ≤ B+U+s-Cell.wallPosition b r s-0 + 1 by linarith [hw s hs,hs.1]).trans
      (Real.add_one_le_exp _)
  exact (upper_bound c hb h' ht hz).trans (Real.exp_le_exp.mpr (by linarith [ht.2]))

def momentEnvelope (A z : ℝ) := Real.exp A * (z * Real.exp (-z))

theorem envelope_integrable (A : ℝ) : IntegrableOn (momentEnvelope A) (Ioi (0:ℝ)) := by
  have he : IntegrableOn (fun z : ℝ => z * Real.exp (-z)) (Ioi (0:ℝ)) := by
    simpa using (integrableOn_rpow_mul_exp_neg_rpow (s := (1:ℝ)) (p := (1:ℝ))
      (by norm_num) zero_lt_one)
  exact he.const_mul _

theorem moment_dom (c : Cell b r) (hb : Shape b) {B U : ℝ}
    (hw : ∀ t ∈ Icc (0:ℝ) 1, Cell.wallPosition b r t ≤ U)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, |m*b t| ≤ B)
    {z : ℝ} (hz : 0 < z) :
    ‖m * (z * c.H 1 z)‖ ≤ momentEnvelope (B+U+1) z := by
  have h := tail c hb hw hu ⟨zero_le_one,le_rfl⟩ hz.le
  rw [(Cell.wall_return hb r).2,zero_add,sub_eq_add_neg,Real.exp_add] at h
  rw [Real.norm_eq_abs,mul_left_comm,abs_mul,abs_of_pos hz,momentEnvelope,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h hz.le

theorem moment_bound (c : Cell b r) (hb : Shape b) {B U : ℝ}
    (hw : ∀ t ∈ Icc (0:ℝ) 1, Cell.wallPosition b r t ≤ U)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, |m*b t| ≤ B) :
    |m * c.moment| ≤ ∫ z in Ioi (0:ℝ), momentEnvelope (B+U+1) z := by
  rw [← Real.norm_eq_abs,Cell.moment,← integral_const_mul]
  apply norm_integral_le_of_norm_le (envelope_integrable _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact moment_dom c hb hw hu hz


/-- Convergence of the scaled first moment from pointwise convergence
at the final wall. All integrability estimates come from the pulse data. -/
theorem moment_limit {b : ℕ → ℝ → ℝ} {m : ℕ → ℝ}
    (c : ∀ i, Cell (b i) r) (hb : ∀ i, Shape (b i)) {B U : ℝ}
    (hw : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, Cell.wallPosition (b i) r t ≤ U)
    (hu : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, |m i*b i t| ≤ B)
    {Y : ℝ → ℝ}
    (hy : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun i => m i * (c i).H 1 z) atTop (𝓝 (Y z))) :
    Tendsto (fun i => m i * (c i).moment) atTop (𝓝 (∫ z in Ioi (0:ℝ), z * Y z)) := by
  simp only [Cell.moment,← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (momentEnvelope (B+U+1))
    ?_ ?_ (envelope_integrable _) ?_
  · exact Eventually.of_forall fun i =>
      ((c i).moment_integrable.const_mul (m i)).aestronglyMeasurable
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact moment_dom (c i) (hb i) (hw i) (hu i) hz
  · filter_upwards [hy] with z hz
    simpa only [mul_left_comm z] using hz.const_mul z


end Transition
end SingleControl.Cone
