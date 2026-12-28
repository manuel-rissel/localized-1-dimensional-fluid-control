module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Clock
public import FlowAnalysis.SobolevMultiplication
public import FlowAnalysis.SobolevPullbackOperator

/-! # Multiplication by the gradient of the prescribed vorticity in Hᵐ

The unit torus stores the values of the physical field at 2πx. All
derivatives in the coefficient are taken in physical coordinates before
this change of variables. We use the cosine clock only to obtain a
jointly smooth coefficient on the whole parameter space.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth)
open GlobalVectorCalculus (planarCurl)
open Periodization (shift)
open SobolevPullbackOperator (smoothOperator)
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus, Plane)}
set_option maxHeartbeats 1200000

private theorem partial_clock {f : ℝ → Plane → ℝ}
    (h : ContDiff ℝ ∞ (Function.uncurry f)) (d : Plane) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => fderiv ℝ (f p.1) p.2 d) := by
  have hf : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Plane => f p.1)) :=
    h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact hf.fderiv_apply contDiff_snd contDiff_const (by simp)

theorem gradient_clock (h : SmoothPath S Y) (hS : 0 ≤ S) (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane =>
      curlGradient Y (Clock.σ S p.1) i (toTorus (period • p.2))) := by
  have hv : ContDiff ℝ ∞ (fun p : ℝ × Plane => lift (Y (Clock.σ S p.1)) p.2) :=
    contDiffOn_univ.mp (h.comp
      (((Clock.smooth S).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p _ => ⟨Clock.mem hS p.1, mem_univ _⟩))
  have hc : ContDiff ℝ ∞ (Function.uncurry (fun r => planarCurl (lift (Y (Clock.σ S r))))) :=
    (partial_clock (f := fun r x => (lift (Y (Clock.σ S r)) x).2) hv.snd (1,0)).sub
      (partial_clock (f := fun r x => (lift (Y (Clock.σ S r)) x).1) hv.fst (0,1))
  simp_rw [curlGradient_lift]
  exact (partial_clock hc (direction i)).comp
    (contDiff_fst.prodMk ((contDiff_const (c := period)).smul contDiff_snd))

namespace Multiplier

def matrix (S : ℝ) (Y : ℝ → C(Torus, Plane)) (r : ℝ) (x : Plane) : Plane →L[ℝ] Plane :=
  curlGradient Y (Clock.σ S r) 0 (toTorus (period • x)) •
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) +
  curlGradient Y (Clock.σ S r) 1 (toTorus (period • x)) •
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

theorem matrix_smooth (h : SmoothPath S Y) (hS : 0 ≤ S) :
    ContDiff ℝ ∞ (Function.uncurry (matrix S Y)) :=
  ((gradient_clock h hS 0).smul contDiff_const).add
    ((gradient_clock h hS 1).smul contDiff_const)

theorem matrix_periodic (S : ℝ) (Y : ℝ → C(Torus, Plane)) (r : ℝ) (x : Plane) (n) :
    matrix S Y r (x + shift 1 n) = matrix S Y r x := by
  have he : toTorus (period • (x + shift 1 n)) = toTorus (period • x) := by
    rw [smul_add, PeriodGeometry.smul_shift]
    exact PeriodGeometry.toTorus_shift period _ _
  simp only [matrix, he]

def geometry (h : SmoothPath S Y) (hS : 0 ≤ S) : ℝ → SobolevWeightedPullback.Data :=
  SobolevMultiplication.multiplicationData _ (matrix_smooth h hS) (matrix_periodic S Y)

def atTime (h : SmoothPath S Y) (t : Time S) : SobolevWeightedPullback.Data :=
  geometry h (t.property.1.trans t.property.2) (Clock.inv S t)

theorem uniform (h : SmoothPath S Y) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Time S, ‖SobolevPullbackOperator.operator (atTime h t) m‖ ≤ C := by
  by_cases hS : 0 ≤ S
  · obtain ⟨C, hC, hb⟩ := SobolevPullbackOperator.exists_uniform_opNorm_bound (geometry h hS)
      (matrix_smooth h hS) contDiff_snd (Icc 0 Real.pi) isCompact_Icc m
    exact ⟨C, hC, fun t => hb _ (Clock.inv_mem S t)⟩
  · exact ⟨0, le_rfl, fun t => (hS (t.property.1.trans t.property.2)).elim⟩

theorem strong_apply (h : SmoothPath S Y) (m : ℕ) (v : Space m) :
    Continuous (fun t : Time S => SobolevPullbackOperator.operator (atTime h t) m v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hS := t.property.1.trans t.property.2
  exact ((SobolevPullbackOperator.continuous_apply (geometry h hS) (matrix_smooth h hS)
    contDiff_snd m v).comp ((Clock.continuous_inv S).comp continuous_subtype_val)).continuousAt

end Multiplier

open Multiplier (matrix atTime strong_apply uniform)

/-- The same-order bounded family v ↦ (v · ∇ curl Y, 0). The last
component vanishes to encode the scalar in the first slot. -/
def multiplier (h : SmoothPath S Y) (m : ℕ) : Perturbation S (Space m) where
  op t := SobolevPullbackOperator.operator (atTime h t) m
  strong := StrongLinearEvolution.continuous_uncurry _ (strong_apply h m)
    (uniform h m).choose (uniform h m).choose_spec.2
  bound := (uniform h m).choose
  nonneg := (uniform h m).choose_spec.1
  estimate := (uniform h m).choose_spec.2

theorem multiplier_smooth (h : SmoothPath S Y) (m : ℕ) (t : Time S) (v : SmoothField) :
    ∃ w : SmoothField, (multiplier h m).op t (ofSmooth m v) = ofSmooth m w ∧
      ∀ x : Plane, w.val x =
        ((v.val x).1 * curlGradient Y t 0 (toTorus (period • x)) +
          (v.val x).2 * curlGradient Y t 1 (toTorus (period • x)), 0) := by
  refine ⟨smoothOperator (atTime h t) v,
    SobolevPullbackOperator.operator_ofSmooth _ _ _, fun x => ?_⟩
  change matrix S Y (Clock.inv S t) x (v.val x) = _
  simp [Multiplier.matrix, Clock.right_inv t.property, mul_comm]

end Planar.Linearised.Periodic
