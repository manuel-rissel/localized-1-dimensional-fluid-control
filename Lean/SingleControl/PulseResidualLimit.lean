module

public import SingleControl.PulseWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disappearance of the nonlinear residual

The spatial norm is L² for the flux itself. The time integrals of those
norms, summed over the whole train, decay like the fourth root of the
mesh. This also bounds pairings with bounded time-dependent tests.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Flux
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {h K C B D M : ℝ} {dom : Domain (interior A) Γ} {z : ℝ → Scalar (interior A)}
  {P : ι → ℝ → Scalar (interior A)} {Y : ℝ → H (interior A)}
  {W : H (interior A)} {S : ι → ℝ}

theorem sum_residual (w : Weights h K C p S) (hD : 0 ≤ D)
    (hb : ∀ i, Bounds dom (P i) z Y (p i).r (p i).stop (S i) D) :
    ∑ i, (∫ t, ‖residual dom (P i t) (z t) (Y t)‖ ∂volume.restrict (times (p i).stop (p i).r)) ≤ D*(K*(3*C))*√√(K*h) :=
  (Finset.sum_le_sum (fun i _ => (hb i).firstBound)).trans (w.small hD)

theorem sum_total (w : Weights h K C p S) (hD : 0 ≤ D)
    (hb : ∀ i, Bounds dom (P i) z Y (p i).r (p i).stop (S i) D)
    (hB : 0 ≤ B) (hW : ∀ᵐ x ∂volume.restrict (interior A), ‖W x‖ ≤ B)
    (hZ : ∀ i, AEStronglyMeasurable z (volume.restrict (times (p i).stop (p i).r))) (hz : ∀ i, ∀ᵐ t ∂volume.restrict (times (p i).stop (p i).r), ‖z t‖ ≤ S i) :
    ∑ i, (∫ t, ‖total dom (p i) (P i) z Y W t‖ ∂volume.restrict (times (p i).stop (p i).r)) ≤
      B*(K*(2*C)) + D*(K*(3*C))*√√(K*h) := by
  refine (Finset.sum_le_sum (fun i _ =>
    ((hb i).total_bound hB hW (hZ i) (hz i)).2)).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add _ (w.small hD)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w.sum_mass hB)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => le_of_eq (by ring)

theorem sum_testing (w : Weights h K C p S) (hD : 0 ≤ D)
    (hb : ∀ i, Bounds dom (P i) z Y (p i).r (p i).stop (S i) D)
    {η : ℝ → H (interior A)} (hM : 0 ≤ M) (he : ∀ i, ∀ᵐ t ∂volume.restrict (times (p i).stop (p i).r), ‖η t‖ ≤ M) :
    |∑ i, (∫ t, ⟪residual dom (P i t) (z t) (Y t),η t⟫_ℝ ∂volume.restrict (times (p i).stop (p i).r))| ≤
      D*(K*(3*C))*√√(K*h)*M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_residual w hD hb) hM)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hb i).first.norm.mul_const _)
  filter_upwards [he i] with t ht
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

theorem residual_limit {κ : Type*} {l : Filter κ} {I : κ → Type*}
    [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot} {S : ∀ n, I n → ℝ}
    {h : κ → ℝ} {z : κ → ℝ → Scalar (interior A)} {Y : κ → ℝ → H (interior A)}
    {P : ∀ n, I n → ℝ → Scalar (interior A)}
    (hh : Tendsto h l (𝓝 0)) (hD : 0 ≤ D)
    (hw : ∀ᶠ n in l, Weights (h n) K C (p n) (S n))
    (hb : ∀ᶠ n in l, ∀ i, Bounds dom (P n i) (z n) (Y n)
      (p n i).r (p n i).stop (S n i) D) :
    Tendsto (fun n => ∑ i, ∫ t in times (p n i).stop (p n i).r,
      ‖residual dom (P n i t) (z n t) (Y n t)‖) l (𝓝 0) := by
  have he : Tendsto (fun n => D*(K*(3*C))*√√(K*h n)) l (𝓝 0) :=
    by simpa using (((hh.const_mul K).sqrt).sqrt).const_mul (D*(K*(3*C)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg
      (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))
  · filter_upwards [hw,hb] with _ w h'
    exact sum_residual w hD h'

end SingleControl.Pulse.Cartesian.Flux
