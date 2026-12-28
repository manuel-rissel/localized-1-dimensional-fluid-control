module

public import SingleControl.PulseLiftLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extending a passive packet by zero on its preceding gap
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 600000

variable {Ω : Set Plane} {s : Slot} {g T : ℝ} {Q : ℝ → Scalar Ω} {R : ℝ → H Ω}

def extend {E : Type} [Zero E] (s : Slot) (Q : ℝ → E) :=
  (Flux.times s.stop s.r).indicator Q

theorem extend_square {E : Type} [NormedAddCommGroup E] {Q : ℝ → E}
    (h : MemLp Q 2 (volume.restrict (Flux.times s.stop s.r))) (T : ℝ) :
    MemLp (extend s Q) 2 (time T) := by
  have p : MemLp (extend s Q) 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr h
  exact p.mono_measure Measure.restrict_le_self

theorem extend_before (h : PassiveFlux s Q R) {t : ℝ} (ht : t ≤ s.stop-s.r^2) :
    extend s Q t = 0 := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [extend,Flux.times,indicator_of_mem (left_mem_Icc.mpr (sub_le_self _ (sq_nonneg s.r))),h.initial]
  exact indicator_of_notMem (fun m => ht.not_ge m.1) _

theorem extend_continuous (h : PassiveFlux s Q R) (hq : ContinuousOn Q (Flux.times s.stop s.r))
    (hz : 0 ≤ s.stop-s.r^2) :
    ContinuousOn (extend s Q) (Icc 0 s.stop) := by
  have ha : ContinuousOn (extend s Q) (Icc 0 (s.stop-s.r^2)) :=
    continuousOn_const.congr (fun _ ht => extend_before h ht.2)
  have hb : ContinuousOn (extend s Q) (Icc (s.stop-s.r^2) s.stop) :=
    hq.congr (fun _ ht => indicator_of_mem ht _)
  rw [← Icc_union_Icc_eq_Icc hz (sub_le_self _ (sq_nonneg s.r))]
  exact ha.union_of_isClosed hb isClosed_Icc isClosed_Icc

theorem extend_flux (h : PassiveFlux s Q R) (hz : 0 ≤ s.stop-s.r^2) :
    WeakFlux s.stop (extend s Q) (extend s R) := by
  intro q t ht
  rw [extend_before h hz,sub_zero,intervalIntegral.integral_of_le ht.1,extend,extend,
    setIntegral_indicator (t := Flux.times s.stop s.r) measurableSet_Icc,h.increment hz q ht.1]
  rcases ht.2.eq_or_lt with rfl|hlt
  · rw [Flux.times,indicator_of_mem (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg s.r))),
      indicator_of_notMem (show s.stop ∉ s.window from fun h => lt_irrefl _ h.2),
      ite_eq_left le_rfl,inner_zero_right,zero_add]
  rw [ite_eq_right hlt.not_ge,add_zero]
  by_cases ht' : s.stop-s.r^2 < t
  · have hw : t ∈ s.window := ⟨ht',hlt⟩
    rw [indicator_of_mem hw,Flux.times,indicator_of_mem (Ioo_subset_Icc_self hw)]
  · rw [indicator_of_notMem (show t ∉ s.window from fun h => ht' h.1)]
    exact congrArg (inner ℝ q.val) (extend_before h (le_of_not_gt ht'))

def shift (s : Slot) (g : ℝ) (r : ℝ) := origin s g + r

theorem shift_measure (s : Slot) (g : ℝ) :
    MeasurePreserving (shift s g) (time (span s g))
      (volume.restrict (Icc (origin s g) s.stop)) := by
  rw [show span s g = s.stop-origin s g by unfold origin span; ring]
  exact EnergyVelocity.restart_measure _ _

theorem shift_into (s : Slot) (g : ℝ) :
    MapsTo (shift s g) (Icc 0 (span s g)) (Icc (origin s g) s.stop) :=
  fun _ h => ⟨le_add_of_nonneg_right h.1,(add_le_add_right h.2 _).trans_eq Slice.stop_eq⟩

theorem shift_square {E : Type} [NormedAddCommGroup E] {A : ℝ → E}
    (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (ha : MemLp A 2 (time T)) :
    MemLp (A ∘ shift s g) 2 (time (span s g)) :=
  (ha.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc hz ht))).comp_measurePreserving
    (shift_measure s g)

theorem shift_continuous {E : Type} [TopologicalSpace E] {A : ℝ → E}
    (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (ha : ContinuousOn A (Icc 0 T)) :
    ContinuousOn (A ∘ shift s g) (Icc 0 (span s g)) :=
  ha.comp (continuous_const.add continuous_id).continuousOn
    ((shift_into s g).mono_right (Icc_subset_Icc hz ht))

theorem shift_flux (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hw : WeakFlux T Q R) (hr : MemLp R 2 (time T)) :
    WeakFlux (span s g) (Q ∘ shift s g) (R ∘ shift s g) := by
  have hm := (shift_into s g).mono_right (Icc_subset_Icc hz ht)
  have h₀ : origin s g ∈ Icc 0 T := ⟨hz,by unfold origin; linarith [sq_nonneg s.r]⟩
  have hi {r : ℝ} (h : r ∈ Icc 0 T) : IntervalIntegrable R volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.1).mpr
      (IntegrableOn.mono_set (hr.integrable (by norm_num)) (Icc_subset_Icc_right h.2))
  intro q t h
  change ⟪q.val,Q (origin s g+t) - Q (origin s g+0)⟫_ℝ =
    ⟪testGrad Ω q,∫ r in (0:ℝ)..t, R (origin s g+r)⟫_ℝ
  have hh : origin s g+t ∈ Icc 0 T := hm h
  rw [intervalIntegral.integral_comp_add_left,add_zero,
    ← sub_sub_sub_cancel_right (Q (origin s g+t)) (Q (origin s g)) (Q 0),
    inner_sub_right,hw q _ hh,hw q _ h₀,← inner_sub_right,
    intervalIntegral.integral_interval_sub_left (hi hh) (hi h₀)]

end SingleControl.Pulse.Cartesian.SlotEnergy
