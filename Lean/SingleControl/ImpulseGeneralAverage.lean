module
public import SingleControl.ImpulseGeneralObservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cell averaging for arbitrary fixed spatial tests -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T t γ δ β : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {q : ∀ n, Cut dom T T γ (h n) β C (p n) l (G n) (P n)}
  {w : ∀ n, κ n × Fin m → ℝ}

private theorem difference_limit {F H : ℕ → Scalar (interior A) → ℝ} {x y : ℝ}
    (dom : Domain (interior A) Γ)
    (hf : ∀ n d e, |F n d - F n e| ≤ x * ‖d-e‖)
    (hh : ∀ n d e, |H n d - H n e| ≤ y * ‖d-e‖)
    (he : ∀ z, Tendsto (fun n => F n (potentialMap dom z) - H n (potentialMap dom z)) atTop (𝓝 0))
    (z : Scalar (interior A)) : Tendsto (fun n => F n z - H n z) atTop (𝓝 0) := by
  refine Calibration.dual_limit (F := fun n d => F n d - H n d) (G := fun _ => 0)
    (C := x+y) (V := 0) dom ?_ (by simp) he z
  intro n d e
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf _ _ _) (hh _ _ _))

theorem point_average (a : ∀ n, Prepared (q n) D L N)
    (c : ∀ n, Cells T (h n) (p n)) (hh : Tendsto h atTop (𝓝 0))
    (ht : t ∈ Icc 0 T) (hr : 0 ≤ R) (hw : ∀ n i, |w n i| ≤ R) (z : Scalar (interior A)) :
    Tendsto (fun n => pointSum (p n) (q n).old (h n) t (w n) z -
      cellSum (c n) (q n).jet t (w n) z) atTop (𝓝 0) := by
  refine difference_limit (F := fun n => pointSum (p n) (q n).old (h n) t (w n))
    (H := fun n => cellSum (c n) (q n).jet t (w n)) dom
    (fun n => point_lip (a n).uniform.weights (a n).samples hr (hw n))
    (fun n => cell_lip (c n) (q n).jet (ht.1.trans ht.2) (a n).uniform.curl hr (hw n)) ?_ z
  intro v
  refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n =>
      (m:ℝ)*(R*h n*(Grid.cost dom D N v + L*‖recover dom v‖))) atTop (𝓝 0) from by
    simpa using (((hh.const_mul R).mul_const
      (Grid.cost dom D N v + L*‖recover dom v‖)).const_mul (m:ℝ)))
  rw [Real.norm_eq_abs]
  exact observe_point (c n) (a n) ht hr (hw n) v

theorem drift_average (a : ∀ n, Prepared (q n) D L N)
    (c : ∀ n, Cells T (h n) (p n)) (hh : Tendsto h atTop (𝓝 0))
    (ht : t ∈ Icc 0 T) (z : Scalar (interior A)) :
    Tendsto (fun n => signedSamples (p n) (q n).σ (q n).Z t z -
      cellSum (c n) (q n).jet t (meanPulse (p n) (q n).σ (h n)) z) atTop (𝓝 0) := by
  let s n := meanPulse (p n) (q n).σ (h n)
  have hs (n) (i) : |s n i| ≤ C := mean_bound (q n) i
  have hv := point_average a c hh ht (q 0).nn hs z
  have hu : Tendsto (fun n => signedSamples (p n) (q n).σ (q n).Z t z -
      pointSum (p n) (q n).old (h n) t (s n) z) atTop (𝓝 0) := by
    refine difference_limit (F := fun n => signedSamples (p n) (q n).σ (q n).Z t)
      (H := fun n => pointSum (p n) (q n).old (h n) t (s n)) dom
      (fun n => (q n).sample_lip (a n).uniform.weights t)
      (fun n => point_lip (a n).uniform.weights (a n).samples (q 0).nn (hs n)) ?_ z
    intro v
    refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n =>
        C*h n*(Grid.cost dom D N v + L*‖recover dom v‖)) atTop (𝓝 0) from by
      simpa using ((hh.const_mul C).mul_const (Grid.cost dom D N v + L*‖recover dom v‖)))
    rw [Real.norm_eq_abs]
    exact observe_drift (a n) ht v
  simpa only [sub_add_sub_cancel,zero_add] using hu.add hv

end SingleControl.ImpulseGeneral
