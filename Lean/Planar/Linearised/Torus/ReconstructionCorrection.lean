module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReconstructionVelocity

/-! # Pointwise evaluation of the nonlocal term in (A.17) -/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space)
open GlobalVectorCalculus (planarCurl)
open Planar.Extras.TorusCurl (K)
set_option maxHeartbeats 450000

theorem eq_of_haar {E : Type*} [TopologicalSpace E] [T2Space E] {f g : Torus → E}
    (hf : Continuous f) (hg : Continuous g) (he : f =ᵐ[haar] g) : f = g := by
  have : haar.IsOpenPosMeasure := by
    unfold haar
    infer_instance
  exact (hf.ae_eq_iff_eq haar hg).mp he

variable {S : ℝ} {Y : ℝ → C(Torus, Plane)}
  (h : SmoothPath S Y) (t : Time S) (v : Space 2) (k : C(Torus, Plane))
  (hk : ∀ i, ∀ᵐ q ∂haar, (K (encode (scalar 2 v)) i q).re = component (k q) i)
include hk

private theorem correction_eq :
    ⇑(readScalar ((correction h 2).op t v)) =
      fun q => (k q).1 * curlGradient Y t 0 q + (k q).2 * curlGradient Y t 1 q := by
  apply eq_of_haar (readScalar ((correction h 2).op t v)).continuous
  · exact (k.continuous.fst.mul (coefficient h 0 t).continuous).add
      (k.continuous.snd.mul (coefficient h 1 t).continuous)
  · have hd := readScalar_ae ((correction h 2).op t v)
    rw [correction_scalar] at hd
    filter_upwards [hd, perturbation_ae h t (scalar 2 v), hk 0, hk 1] with q hq hp h₀ h₁
    rw [hq, hp, Fin.sum_univ_two, h₀, h₁]
    rfl

theorem correction_value (q : Torus) :
    readScalar ((correction h 2).op t v) q =
      fderiv ℝ (planarCurl (lift (Y t))) (representative q) (k q) :=
  (congrFun (correction_eq h t v k hk) q).trans
    (PhysicalStress.clm_apply_coordinates _ (k q)).symm

theorem correction_lift (x : Plane) :
    scalarLift (readScalar ((correction h 2).op t v)) x =
      fderiv ℝ (planarCurl (lift (Y t))) x (lift k x) := by
  simp only [scalarLift, correction_eq h t v k hk, curlGradient_lift]
  exact (PhysicalStress.clm_apply_coordinates _ (k (toTorus x))).symm

end Planar.Linearised.Periodic
