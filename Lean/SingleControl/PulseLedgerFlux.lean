module

public import SingleControl.PulseLedger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Work against the velocity in all started slots
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  {T t : ℝ} {R : ι → ℝ → E} {p : ι → Slot} {U : ℝ → E}

def begins (p : ι → Slot) (i : ι) := (p i).stop - (p i).r^2

def ends (p : ι → Slot) (i : ι) := (p i).stop

omit [Fintype ι] in
theorem SquareField.integrable (hr : SquareField p R) (i : ι) :
    IntegrableOn (R i) (Flux.times (p i).stop (p i).r) := by
  have := Flux.finite_duration (p i).stop (p i).r
  exact (hr i).integrable (by norm_num)

theorem SquareField.work (hr : SquareField p R) (hu : MemLp U 2 (time T))
    (ht : t ∈ Icc 0 T) (M : ι → ℝ)
    (hm : ∀ i, ∀ᵐ r ∂volume.restrict (Ioc 0 t ∩ Flux.times (p i).stop (p i).r),
      ‖U r‖ ≤ M i) (hn : ∀ i, 0 ≤ M i) :
    (∫ r in Ioc 0 t, ‖pulseField p R r‖*‖U r‖) ≤
      ∑ i ∈ arrived (begins p) t, (∫ r in Flux.times (p i).stop (p i).r, ‖R i r‖)*M i := by
  let I := fun i => Flux.times (p i).stop (p i).r
  let G := fun i r => (I i).indicator (fun s => ‖R i s‖ * M i) r
  have hg (i) : Integrable (G i) volume :=
    IntegrableOn.integrable_indicator ((hr.integrable i).norm.mul_const (M i)) measurableSet_Icc
  have hs : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hi := (((hr.mem T).norm.integrable_mul hu.norm).mono_measure hs)
  have h (i) : ∀ᵐ r ∂volume.restrict (Ioc 0 t),
      ‖(I i).indicator (R i) r‖ * ‖U r‖ ≤ G i r := by
    have hh := hm i
    rw [Flux.times,inter_comm,← Measure.restrict_restrict measurableSet_Icc,ae_restrict_iff' measurableSet_Icc] at hh
    filter_upwards [hh] with r h'
    by_cases ha : r ∈ I i
    · unfold G
      rw [indicator_of_mem ha,indicator_of_mem ha]
      exact mul_le_mul_of_nonneg_left (h' ha) (norm_nonneg _)
    · simp [G,ha]
  have he : (∫ r in Ioc 0 t, ‖pulseField p R r‖*‖U r‖) ≤
      ∫ r in Ioc 0 t, ∑ i, G i r := by
    apply integral_mono_ae hi (integrable_finsetSum _ (fun i _ => (hg i).integrableOn))
    filter_upwards [ae_all_iff.mpr h] with r hr
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hr i)
  rw [integral_finsetSum _ (fun i _ => (hg i).integrableOn)] at he
  refine he.trans ?_
  rw [arrived,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  unfold G
  rw [setIntegral_indicator (t := I i) measurableSet_Icc]
  split
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (setIntegral_mono_set (hr.integrable i).norm
      (Eventually.of_forall fun r => norm_nonneg _) (Eventually.of_forall fun _ =>
        @inter_subset_right _ (Ioc 0 t) (I i) _)) (hn i)
  · rename_i h
    have hd : Ioc 0 t ∩ I i = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hr => h (hr.2.1.trans hr.1.2))
    rw [hd,setIntegral_empty]

end SingleControl.Pulse.Cartesian
