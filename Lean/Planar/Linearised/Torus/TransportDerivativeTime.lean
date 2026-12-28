module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.TransportDerivativeCoefficients
public import Planar.Linearised.Torus.ReconstructionLift

/-! # Repeated time differentiation of the two spatial terms

Bilinearity allows all time derivatives to be taken on the closed interval
in the indicated Sobolev spaces. Only the transport of the unknown loses
a spatial derivative.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators

open Set FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space ofSmooth)
open RealSobolevScale (lower)
open GlobalVectorCalculus (planarCurl)
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
set_option maxHeartbeats 750000

private theorem scale_space {f : ℝ → Plane → ℝ}
    (h : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => period⁻¹ * f p.1 (period • p.2)) (Icc 0 S ×ˢ univ) :=
  contDiffOn_const.mul (h.comp (contDiff_fst.prodMk
    ((contDiff_const (c := period)).fun_smul contDiff_snd)).contDiffOn
      (fun _ hp => ⟨hp.1,mem_univ _⟩))

theorem smooth_background (m : ℕ) :
    ContDiffOn ℝ ∞ (fun r => ofSmooth m (A.background (A.flow.transport.clip r))) (Icc 0 S) := by
  apply lift_joint A.flow.time (fun t x => period⁻¹ • lift (Y t) (period • x)) _ A.background
    (fun _ => rfl)
  exact (contDiffOn_const (c := period⁻¹)).smul (A.path.comp
    (contDiff_fst.prodMk ((contDiff_const (c := period)).fun_smul contDiff_snd)).contDiffOn
      (fun _ hp => ⟨hp.1,mem_univ _⟩))

theorem smooth_rotation (m : ℕ) :
    ContDiffOn ℝ ∞ (fun r => ofSmooth m (A.rotation (A.flow.transport.clip r))) (Icc 0 S) := by
  apply lift_joint A.flow.time
    (fun t x => (period⁻¹ * planarCurl (lift (Y t)) (period • x),0)) _ A.rotation (fun _ => rfl)
  exact (scale_space (f := fun t => planarCurl (lift (Y t))) (curl_path A.path)).prodMk
    contDiffOn_const

theorem smooth_advection (m : ℕ) {n : ℕ} {v : ℝ → Space (m+1)}
    (hv : ContDiffOn ℝ n v (Icc 0 S)) :
    ContDiffOn ℝ n (fun r => A.advection m (A.flow.transport.clip r) (v r)) (Icc 0 S) := by
  have hb := contDiffOn_infty.mp (A.smooth_background (m+2)) n
  apply (((Convection.left m).choose.contDiff.comp_contDiffOn hb).clm_apply hv).congr
  exact fun t _ => A.advection_product m _ _

theorem smooth_correction (m : ℕ) {n : ℕ} {w : ℝ → Space m}
    (hw : ContDiffOn ℝ n w (Icc 0 S)) :
    ContDiffOn ℝ n (fun r => (correction A.path m).op (A.flow.transport.clip r) (w r))
      (Icc 0 S) := by
  let J := (lower m (m+1) (Nat.le_succ m)).comp (reconstruct m)
  have hc := contDiffOn_infty.mp (A.smooth_rotation (m+3)) n
  have hj := J.contDiff.comp_contDiffOn hw
  apply (((Convection.right m).choose.contDiff.comp_contDiffOn hj).clm_apply hc).congr
  exact fun t _ => A.multiplier_product m _ (J (w t))

end Planar.Linearised.Periodic.Operators
