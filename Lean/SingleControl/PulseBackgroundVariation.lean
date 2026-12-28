module
public import SingleControl.PulseBackground
public import SingleControl.PulseBackgroundSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local integral estimate from the variation on one cell -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (smooth_slice smooth_time wall)
open Planar.WallData (HasTrace read read_ae joint_restrict restrictTo read_derivative joint_read)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {T B l r : ℝ} {β : ℝ → ℝ} {F : ℝ → H Ω}
  {g : Flow}

namespace Ambient
variable (a : Ambient dom T B β F g) {X : Type*} [MetricSpace X] {z : ℝ → X} {K : ℝ}

theorem increment {x y : ℝ} (hK : 0 ≤ K)
    (h : ∀ p ∈ closure Ω, ‖g y p - g x p‖ ≤ K * dist (z y) (z x)) :
    ‖a.background.z y - a.background.z x‖ ≤ factor dom * K * dist (z y) (z x) := by
  rw [mul_assoc]
  refine factor_norm dom (mul_nonneg hK dist_nonneg) ?_
  filter_upwards [read_ae dom (smooth_slice a.smooth y).continuous,
    read_ae dom (smooth_slice a.smooth x).continuous,
    Lp.coeFn_sub (a.background.z y) (a.background.z x),ae_restrict_mem dom.isOpen.measurableSet]
    with p hy hx he hp
  rw [he,Pi.sub_apply]
  change ‖read dom (smooth_slice a.smooth y).continuous p -
    read dom (smooth_slice a.smooth x).continuous p‖ ≤ _
  rw [hy,hx]
  exact h p (subset_closure hp)

theorem variation_of_bv (hlr : l ≤ r) (hK : 0 ≤ K)
    (hz : BoundedVariationOn z (Icc l r))
    (h : ∀ x y, l ≤ x → x ≤ y → y ≤ r → ∀ p ∈ closure Ω,
      ‖g y p - g x p‖ ≤ K * dist (z y) (z x)) :
    (∫ t in Icc l r, ‖a.background.d t‖) ≤
      factor dom * K * (eVariationOn z (Icc l r)).toReal := by
  have hv : Continuous a.background.d := joint_read dom a.slice a.joint
  have hu : ∀ t, HasDerivAt a.background.z (a.background.d t) t :=
    read_derivative dom (fun t => (smooth_slice a.smooth t).continuous)
      a.slice a.joint (smooth_time a.smooth)
  exact CellVariation.of_bv hv hu hlr (mul_nonneg (factor_pos dom).le hK) hz
    (fun x y hx hxy hy => a.increment hK (h x y hx hxy hy))

/-- Use only the cell containing this enlarged slot. The bound is
independent of all other cells and of the size of the time derivative. -/
theorem slot {s : Slot} {q : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hb : Icc (origin s q) s.stop ⊆ Icc l r)
    (hz : BoundedVariationOn z (Icc l r))
    (h : ∀ x y, l ≤ x → x ≤ y → y ≤ r → ∀ p ∈ closure Ω,
      ‖g y p - g x p‖ ≤ K * dist (z y) (z x))
    (hv : factor dom * K * (eVariationOn z (Icc l r)).toReal ≤ B) :
    (∫ t in Icc (origin s q) s.stop, ‖a.background.d t‖) ≤ B := by
  have ho : origin s q ≤ s.stop :=
    (sub_le_self _ hq).trans (sub_le_self _ (sq_nonneg _))
  have hlr : l ≤ r := (hb (left_mem_Icc.mpr ho)).1.trans (hb (left_mem_Icc.mpr ho)).2
  have hc : Continuous a.background.d := joint_read dom a.slice a.joint
  exact (setIntegral_mono_set (hc.norm.continuousOn.integrableOn_compact isCompact_Icc)
    (.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => @hb _)).trans
      ((a.variation_of_bv hlr hK hz h).trans hv)

end Ambient
end SingleControl.ImpulseGeneral
