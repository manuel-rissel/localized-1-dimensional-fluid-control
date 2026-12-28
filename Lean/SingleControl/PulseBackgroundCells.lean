module
public import SingleControl.PulseBackgroundWall
public import SingleControl.PulseRestartSpacing
public import SingleControl.ImpulseGeneralCells
import Mathlib.Tactic.Abel

/-! # The integral of the spatial sup norm on each enlarged slot -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (smooth_slice smooth_time)
open Planar.WallData (Wall Extension restrictTo joint_restrict)
open scoped ContDiff Topology Interval ENNReal

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {T B K l r : ℝ} {β : ℝ → ℝ}
    {F : ℝ → H Ω} {g : Flow}

namespace Ambient
variable (a : Ambient dom T B β F g)

/-- Differentiate the continuous representative on the closed domain
before taking its L² class. -/
theorem derivative_sup (t : ℝ) :
    HasDerivAt (fun r => restrictTo dom (smooth_slice a.smooth r).continuous)
      (restrictTo dom (a.slice t)) t := by
  let u := fun r => restrictTo dom (smooth_slice a.smooth r).continuous
  let v := fun r => restrictTo dom (a.slice r)
  have hv : Continuous v := joint_restrict dom a.slice a.joint
  have hi (r : ℝ) : IntervalIntegrable v volume 0 r := hv.intervalIntegrable _ _
  have he : u = fun r => u 0 + ∫ s in (0:ℝ)..r, v s := by
    funext r
    ext x
    let L := ContinuousMap.evalCLM ℝ (M := ℝ) x
    have hh : (∫ s in (0:ℝ)..r, L (v s)) = L (u r) - L (u 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => L (u s))
        (fun s _ => smooth_time a.smooth s x) ((L.continuous.comp hv).intervalIntegrable _ _)
    change L (u r) = L (u 0) + L (∫ s in (0:ℝ)..r, v s)
    rw [← L.intervalIntegral_comp_comm (hi r),hh]
    abel
  change HasDerivAt u (v t) t
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hi t)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add _

theorem speed_of_bv {X : Type*} [MetricSpace X] {z : ℝ → X}
    (hlr : l ≤ r) (hK : 0 ≤ K) (hz : BoundedVariationOn z (Icc l r))
    (h : ∀ x y, l ≤ x → x ≤ y → y ≤ r → ∀ p ∈ closure Ω,
      ‖g y p - g x p‖ ≤ K * dist (z y) (z x)) :
    (∫ t in Icc l r, factor dom * a.speed t) ≤
      factor dom * K * (eVariationOn z (Icc l r)).toReal := by
  rw [integral_const_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left
    (CellVariation.of_bv (joint_restrict dom a.slice a.joint)
      a.derivative_sup hlr hK hz ?_) (factor_pos dom).le
  intro x y hx hxy hy
  exact (ContinuousMap.norm_le _ (mul_nonneg hK dist_nonneg)).mpr
    (fun p => h x y hx hxy hy p p.property)

end Ambient

namespace ExtensionBounds
open SingleControl.PulseRestart (gap inside_cell)
variable {c : Wall dom} {e : Extension c} {f : ℝ → ℝ → ℝ}
  {M h C d : ℝ} {κ : Type} {m : ℕ} {p : κ × Fin m → Slot}

/-- Uniform variation in the C² norm on each cell pays the precise
sup-norm cost of the enlarged slot in the restart construction. -/
theorem cells (hc : Estimate Ω e.apply K)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : ∀ t, Function.Periodic (f t) c.L)
    (a : Ambient dom T B β F (lift e f)) (u : Cells T h p)
    (hsmall : C^2*h ≤ d/2)
    (hr : ∀ i, (p i).r ≤ C*h)
    (hv : ∀ i, BoundedVariationOn (jet c hf) (Icc ((u.J i).stop-h) (u.J i).stop))
    (hm : ∀ i, (eVariationOn (jet c hf) (Icc ((u.J i).stop-h) (u.J i).stop)).toReal ≤ M)
    (hB : factor dom * K * M ≤ B)
    (he : ∀ i, (u.J i.1).stop - h + d*h ≤ (p i).stop) :
    ∀ i, (∫ t in Icc (origin (p i) (gap d*h)) (p i).stop, factor dom * a.speed t) ≤ B := by
  intro i
  have hb := Icc_subset_Icc (inside_cell u.step hsmall (hr i) (he i)) (u.inside i).2
  have h₀ : Continuous (fun t => factor dom * a.speed t) :=
    continuous_const.mul a.continuous_speed
  have h₁ := a.speed_of_bv (sub_le_self _ u.step.le) hc.nonneg (hv i.1)
    (fun x y _ _ _ => jet_increment hc hf hp x y)
  have h₂ := mul_le_mul_of_nonneg_left (hm i.1) (mul_nonneg (factor_pos dom).le hc.nonneg)
  refine (setIntegral_mono_set (h₀.continuousOn.integrableOn_compact isCompact_Icc)
    ?_ (Eventually.of_forall fun _ => @hb _)).trans (h₁.trans (h₂.trans hB))
  exact Eventually.of_forall fun _ => mul_nonneg (factor_pos dom).le (norm_nonneg _)

theorem cells_eventually {X : ℕ → Type} {w : ℕ → ℝ → ℝ → ℝ}
    {β' : ℕ → ℝ → ℝ} {h : ℕ → ℝ} {p : ∀ n, X n × Fin m → Slot}
    (hc : Estimate Ω e.apply K)
    (hf : ∀ n, ContDiff ℝ ∞ (Function.uncurry (w n)))
    (hp : ∀ n t, Function.Periodic (w n t) c.L)
    (a : ∀ n, Ambient dom T B (β' n) F (lift e (w n)))
    (u : ∀ n, Cells T (h n) (p n)) (hd : 0 < d) (hh : Tendsto h atTop (𝓝 0))
    (hr : ∀ n i, (p n i).r ≤ C*h n)
    (hv : ∀ n i, BoundedVariationOn (jet c (hf n))
      (Icc (((u n).J i).stop-h n) ((u n).J i).stop))
    (hm : ∀ n i, (eVariationOn (jet c (hf n))
      (Icc (((u n).J i).stop-h n) ((u n).J i).stop)).toReal ≤ M)
    (hB : factor dom * K * M ≤ B)
    (he : ∀ n i, ((u n).J i.1).stop - h n + d*h n ≤ (p n i).stop) :
    ∀ᶠ n in atTop, ∀ i, (∫ t in Icc (origin (p n i) (gap d*h n)) (p n i).stop,
        factor dom * (a n).speed t) ≤ B := by
  have hs : Tendsto (fun n => C^2 * h n) atTop (𝓝 0) := by simpa using hh.const_mul (C^2)
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos hd))] with n hn
  exact cells hc (hf n) (hp n) (a n) (u n) (le_of_lt hn) (hr n) (hv n) (hm n) hB (he n)

/-- The corresponding L² derivative estimate used by the raw pulse equation. -/
theorem cells_variation (hc : Estimate Ω e.apply K)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : ∀ t, Function.Periodic (f t) c.L)
    (a : Ambient dom T B β F (lift e f)) (u : Cells T h p)
    (hsmall : C^2*h ≤ d/2)
    (hr : ∀ i, (p i).r ≤ C*h)
    (hv : ∀ i, BoundedVariationOn (jet c hf) (Icc ((u.J i).stop-h) (u.J i).stop))
    (hm : ∀ i, (eVariationOn (jet c hf) (Icc ((u.J i).stop-h) (u.J i).stop)).toReal ≤ M)
    (hB : factor dom * K * M ≤ B)
    (he : ∀ i, (u.J i.1).stop - h + d*h ≤ (p i).stop) :
    ∀ i, (∫ t in Icc (origin (p i) (gap d*h)) (p i).stop, ‖a.background.d t‖) ≤ B :=
  fun i => a.variation (cells hc hf hp a u hsmall hr hv hm hB he i)

theorem cells_variation_eventually {X : ℕ → Type} {w : ℕ → ℝ → ℝ → ℝ}
    {β' : ℕ → ℝ → ℝ} {h : ℕ → ℝ} {p : ∀ n, X n × Fin m → Slot}
    (hc : Estimate Ω e.apply K)
    (hf : ∀ n, ContDiff ℝ ∞ (Function.uncurry (w n)))
    (hp : ∀ n t, Function.Periodic (w n t) c.L)
    (a : ∀ n, Ambient dom T B (β' n) F (lift e (w n)))
    (u : ∀ n, Cells T (h n) (p n)) (hd : 0 < d) (hh : Tendsto h atTop (𝓝 0))
    (hr : ∀ n i, (p n i).r ≤ C*h n)
    (hv : ∀ n i, BoundedVariationOn (jet c (hf n))
      (Icc (((u n).J i).stop-h n) ((u n).J i).stop))
    (hm : ∀ n i, (eVariationOn (jet c (hf n))
      (Icc (((u n).J i).stop-h n) ((u n).J i).stop)).toReal ≤ M)
    (hB : factor dom * K * M ≤ B)
    (he : ∀ n i, ((u n).J i.1).stop - h n + d*h n ≤ (p n i).stop) :
    ∀ᶠ n in atTop, ∀ i, (∫ t in Icc (origin (p n i) (gap d*h n)) (p n i).stop,
        ‖(a n).background.d t‖) ≤ B := by
  filter_upwards [cells_eventually hc hf hp a u hd hh hr hv hm hB he] with n hn
  exact fun i => (a n).variation (hn i)

end ExtensionBounds

end SingleControl.ImpulseGeneral
