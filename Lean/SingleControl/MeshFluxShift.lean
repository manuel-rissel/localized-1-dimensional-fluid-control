module
public import SingleControl.MeshToll
public import SingleControl.MeshSampleEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Translating a physical balance to the sampling interval -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time shift_ae shift_preserves)

variable {Ω : Set Plane} {T a d : ℝ} {Q : ℝ → Scalar Ω} {R : ℝ → H Ω}

theorem free_shift (ha : 0 ≤ a) (hd : 0 ≤ d) (he : a+d ≤ T)
    (hw : WeakFlux T Q R) (hr : MemLp R 2 (time T)) :
    WeakFlux d (fun t => Q (a+t)) (fun t => R (a+t)) := by
  have hm : MapsTo (fun t => a+t) (Icc 0 d) (Icc 0 T) :=
    fun _ ht => ⟨add_nonneg ha ht.1,(add_le_add_right ht.2 a).trans he⟩
  have h₀ : a ∈ Icc 0 T := ⟨ha,(le_add_of_nonneg_right hd).trans he⟩
  have hi {r : ℝ} (h : r ∈ Icc 0 T) : IntervalIntegrable R volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.1).mpr
      (IntegrableOn.mono_set (hr.integrable (by norm_num)) (Icc_subset_Icc_right h.2))
  intro q t h
  change ⟪q.val,Q (a+t) - Q (a+0)⟫_ℝ =
    ⟪testGrad Ω q,∫ r in (0:ℝ)..t, R (a+r)⟫_ℝ
  have hh : a+t ∈ Icc 0 T := hm h
  rw [intervalIntegral.integral_comp_add_left,add_zero,
    ← sub_sub_sub_cancel_right (Q (a+t)) (Q (a)) (Q 0),
    inner_sub_right,hw q _ hh,hw q _ h₀,← inner_sub_right,
    intervalIntegral.integral_interval_sub_left (hi hh) (hi h₀)]

theorem free_square {E : Type} [NormedAddCommGroup E] {G : ℝ → E}
    (ha : 0 ≤ a) (he : a+d ≤ T) (hr : MemLp G 2 (time T)) :
    MemLp (fun t => G (a+t)) 2 (time d) :=
  (hr.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc ha he))).comp_measurePreserving
    (shift_preserves a d)

end SingleControl.Mesh.Energy
