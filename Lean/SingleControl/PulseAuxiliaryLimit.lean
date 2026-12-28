module

public import SingleControl.PulseAuxiliary
public import SingleControl.PulseDualLimit
public import SingleControl.PulseCurlCompact
import Mathlib.Tactic.Positivity

/-!
# Passage to the limit for auxiliary velocities and ordinary pulse errors

The compactness conclusion applies to the equations with jumps. The
cancellation conclusion concerns the signed ordinary drift, independently
of any additional drift resulting from old-fluid transport.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Auxiliary
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

set_option maxHeartbeats 1900000

variable {A Γ : Set Plane} {I : ℕ → Type*} [∀ n, Fintype (I n)]
  {p : ∀ n, I n → Slot} {T Δ C R L M : ℝ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)} {ρ : ℝ → ℝ}

local notation "μT" => (volume.restrict (Icc 0 T))

theorem compact (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (hT : 0 ≤ T) (z : ℕ → Lp (Scalar (interior A)) 2 μT)
    (hb : ∀ n, ‖z n‖ ≤ M) (hu : ∀ n, z n =ᵐ[μT] Z n)
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : Lp (Scalar (interior A)) 2 μT), StrictMono φ ∧
      Tendsto (fun n => (recover dom).compLpL 2 μT (z (φ n))) atTop
        (𝓝 ((recover dom).compLpL 2 μT w)) ∧ ‖w‖ ≤ M ∧
      ∀ L : Lp (Scalar (interior A)) 2 μT →L[ℝ] ℝ,
        Tendsto (fun n => L (z (φ n))) atTop (𝓝 (L w)) := by
  have hC := (q 0).weights.factor
  exact curl_compact dom hT hC z Z hb hu hs (fun w =>
    ⟨variationCost dom C w,variationCost_nonneg dom hC w,fun n => (q n).variation w⟩)

theorem drift_vanishes (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (hT : 0 ≤ T) (hh : Tendsto h atTop (𝓝 0))
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hr : Continuous ρ) (hr' : ∀ t ∈ Icc 0 T, |ρ t| ≤ R)
    (hl : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → |ρ y - ρ x| ≤ L * (y-x))
    (ξ : Scalar (interior A)) :
    Tendsto (fun n => drift T (p n) ρ (Z n) ξ) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => C*h n) atTop (𝓝 0) := by simpa using hh.const_mul C
  have hd (n : ℕ) : DriftData T Δ (C*(2*C)) R (p n) ρ (Z n) (q n).S :=
    (q n).weights.drift_data hT (q n).packed hr hr' (q n).measurable (q n).samples
  exact drift_limit_dual dom (Eventually.of_forall hd) hb (Eventually.of_forall (fun n =>
    ⟨mul_nonneg (q n).weights.factor (q n).weights.step.le,(q n).weights.mass⟩)) hl
    (Eventually.of_forall hs) (fun w => ⟨variationCost dom C w,
      Eventually.of_forall (fun n => (q n).variation w)⟩) ξ

theorem residual_vanishes (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, ∫ t in Flux.times (p n i).stop (p n i).r,
      ‖Flux.residual dom ((q n).P i t) (Z n t) ((q n).Y t)‖) atTop (𝓝 0) :=
  Flux.residual_limit hh (q 0).weights.factor
    (Eventually.of_forall (fun n => (q n).weights))
    (Eventually.of_forall (fun n => (q n).residual))

end SingleControl.Pulse.Cartesian.Auxiliary
