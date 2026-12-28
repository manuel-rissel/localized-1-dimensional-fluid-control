module

public import SingleControl.PulseDecay
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A heat potential with a continuous density

On a compact time interval the kernel and its normal derivatives have one
common bound. Joint continuity follows by dominated convergence away from
the single source time that coincides with the observation time.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Heat
open Set MeasureTheory Real Filter Topology

def slab : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ici 0

def layer (K : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t z : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, K t s z * g s

structure Kernel (K : ℝ → ℝ → ℝ → ℝ) (M : ℝ) : Prop where
  nn : 0 ≤ M
  meas : ∀ t z, Measurable (fun s => K t s z)
  cont : ∀ t s z, s < t → ContinuousAt (fun x : ℝ × ℝ => K x.1 s x.2) (t,z)
  bound : ∀ t ∈ Icc (0:ℝ) 1, ∀ s, 0 < s → s < t → ∀ z, 0 ≤ z → |K t s z| ≤ M * exp (-z)

namespace Kernel
variable {K J : ℝ → ℝ → ℝ → ℝ} {M : ℝ} {g : ℝ → ℝ} (k : Kernel K M)

private lemma ne (t : ℝ) (μ : Measure ℝ) [NullSingletonClass μ] : ∀ᵐ s ∂μ, s ≠ t :=
  (ae_iff.mpr (by simp))

include k in
lemma bound' {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : 0 < s) (hst : s < t)
    {z : ℝ} (hz : 0 ≤ z) : ‖K t s z‖ ≤ M := by
  rw [Real.norm_eq_abs]
  exact (k.bound t ht s hs hst z hz).trans
    (mul_le_of_le_one_right k.nn (exp_le_one_iff.mpr (neg_nonpos.mpr hz)))

include k in
lemma contLayer (hg : Continuous g) : ContinuousOn (Function.uncurry (layer K g)) slab := by
  let f : ℝ × ℝ → ℝ → ℝ := fun x s => if s < x.1 then K x.1 s x.2 * g s else 0
  have he : EqOn (Function.uncurry (layer K g))
      (fun x => ∫ s in Ioc (0:ℝ) 1, f x s) slab := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    change (∫ s in (0:ℝ)..t, K t s z * g s) = ∫ s in Ioc (0:ℝ) 1,
      (Iio t).indicator (fun u => K t u z * g u) s
    have he' : (Ioc (0:ℝ) 1 ∩ Iio t) = Ioo 0 t := by
      ext s
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans ht.2⟩,h.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iio,he',intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo]
  apply ContinuousOn.congr _ he
  intro x hx
  have hi := (hg.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  refine continuousWithinAt_of_dominated (F := f) ?_ ?_ (hi.norm.const_mul M) ?_
  · exact .of_forall fun y => (Measurable.ite
      (measurableSet_lt measurable_id measurable_const)
      ((k.meas _ _).mul hg.measurable) measurable_const).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    unfold f
    split_ifs with h
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (k.bound' hy.1 hs.1 h hy.2) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg k.nn (norm_nonneg _)
  · filter_upwards [ne x.1 _] with s hs
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hs with h|h
    · refine ((k.cont x.1 s x.2 h).mul (continuousAt_const (y := g s))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt h] with y hy
      exact ite_eq_left hy
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const h] with y hy
      exact ite_eq_right (not_lt_of_ge hy.le)

include k in
lemma intLayer (hg : Continuous g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℝ} (hz : 0 ≤ z) :
    IntervalIntegrable (fun s => K t s z * g s) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine Integrable.bdd_mul (c := M)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hg.intervalIntegrable 0 t))
    (k.meas _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ne t _] with s hs hs'
  exact k.bound' ht hs.1 (lt_of_le_of_ne hs.2 hs') hz

include k in
lemma decay (hg : Continuous g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℝ} (hz : 0 ≤ z) :
    |layer K g t z| ≤ (M * ∫ s in Ioc (0:ℝ) 1, ‖g s‖) * exp (-z) := by
  have hi := (hg.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  rw [layer,intervalIntegral.integral_of_le ht.1,← Real.norm_eq_abs]
  have hsub : Ioc (0:ℝ) t ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ht.2
  refine (norm_integral_le_of_norm_le ((hi.mono_set hsub).norm.const_mul (M * exp (-z))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,ne t _] with s hs hs'
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using k.bound t ht s hs.1 (lt_of_le_of_ne hs.2 hs') z hz) (norm_nonneg _)
  · rw [integral_const_mul,mul_right_comm M _ (exp (-z))]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi.norm (.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => @hsub _))
      (mul_nonneg k.nn (exp_pos _).le)

include k in
lemma space (j : Kernel J M) (hg : Continuous g)
    (hd : ∀ t s : ℝ, s < t → ∀ z : ℝ, HasDerivAt (K t s) (J t s z) z)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (layer K g t) (layer J g t z) z := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
    (hg.intervalIntegrable (μ := volume) 0 t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s => K t s y * g s) (F' := fun y s => J t s y * g s)
    (Ioi_mem_nhds hz)
    (.of_forall fun y => ((k.meas t y).mul hg.measurable).aestronglyMeasurable)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (k.intLayer hg ht hz.le))
    ((j.meas t z).mul hg.measurable).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ne t _] with s hs hs'
      intro y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (j.bound' ht hs.1 (lt_of_le_of_ne hs.2 hs') (le_of_lt hy)) (norm_nonneg _))
    (hi.norm.const_mul M)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ne t _] with s hs hs'
      intro y _
      exact (hd t s (lt_of_le_of_ne hs.2 hs') y).mul_const (g s))
  unfold layer
  simp only [intervalIntegral.integral_of_le ht.1]
  exact h.2

end Kernel

namespace Drift
variable (P : Drift)

lemma kernelR : Kernel P.R P.N := by
  refine ⟨P.nonnegN,?_,?_,?_⟩
  · intro t z
    simp only [R,G,J,F,W,X]
    fun_prop
  · intro t s z hst
    have hp := sqrt_pos.mpr (sub_pos.mpr hst)
    simp only [R,G,J,F,W,X]
    fun_prop (disch := positivity)
  · intro t ht s hs hst z hz
    exact (P.decay ht (by linarith) hst (by linarith [ht.2]) hz).1

lemma kernelZ : Kernel P.Z P.N := by
  refine ⟨P.nonnegN,?_,?_,?_⟩
  · intro t z
    simp only [Z,J,F,W,X]
    fun_prop
  · intro t s z hst
    have hp := sqrt_pos.mpr (sub_pos.mpr hst)
    simp only [Z,J,F,W,X]
    fun_prop (disch := positivity)
  · intro t ht s hs hst z hz
    exact (P.decay ht (by linarith) hst (by linarith [ht.2]) hz).2.1

lemma kernelY : Kernel P.Y P.N := by
  refine ⟨P.nonnegN,?_,?_,?_⟩
  · intro t z
    simp only [Y,F,W,X]
    fun_prop
  · intro t s z hst
    have hp := sqrt_pos.mpr (sub_pos.mpr hst)
    simp only [Y,F,W,X]
    fun_prop (disch := positivity)
  · intro t ht s hs hst z hz
    exact (P.decay ht (by linarith) hst (by linarith [ht.2]) hz).2.2.1

lemma kernelT : Kernel P.T P.N := by
  refine ⟨P.nonnegN,?_,?_,?_⟩
  · intro t z
    simp only [T,Y,Z,J,F,W,X]
    fun_prop
  · intro t s z hst
    have hp := sqrt_pos.mpr (sub_pos.mpr hst)
    simp only [T,Y,Z,J,F,W,X]
    fun_prop (disch := positivity)
  · intro t ht s hs hst z hz
    exact (P.decay ht (by linarith) hst (by linarith [ht.2]) hz).2.2.2

end Drift
end SingleControl.Pulse.Heat
