module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReconstructionHodge
public import Planar.FourierControl.Euler
public import ControlFoundations.PhysicalMatching
public import FlowAnalysis.LinearizedVorticityOperator

/-! # Curl of the unit-cell states used by the periodic return rule

The coordinate rescaling multiplies velocities and distances by the
same factor. Curl therefore descends without an amplitude factor.
The map is defined on the whole order-one space so that graph limits
can be taken before restricting to real solenoidal velocities.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Return

open MeasureTheory FlowAnalysis ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (representativeField lift_representativeField)
open RealSmoothSobolev (SmoothField realize ofSmooth smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open LinearizedVorticityOperator (mixed)
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

def curlMap : Planar.FourierControl.H1 →L[ℝ] Scalar :=
  let J := ((PeriodL2.pullback period_pos).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((TorusSobolev.inclusion (↑(0 : ℕ)) (Nat.cast_nonneg _)).comp
      (SmoothVorticity.curlNat 0))).restrictScalars ℝ
  (Complex.reCLM.compLpL 2 haar).comp
    ((PiLp.proj 2 (fun _ : Fin 2 => Lp ℂ 2 haar) 0).comp J)

theorem smooth_rep (u : SmoothField) : IsSmooth (representativeField u) := by
  rw [IsSmooth, lift_representativeField]
  exact PeriodGeometry.smooth _

theorem div_rep {u : SmoothField} (hu : u ∈ solenoidalFields) (x : Plane) :
    divergence (lift (representativeField u)) x = 0 := by
  rw [lift_representativeField]
  exact (PeriodDifferential.divergence_rescale period_pos u x).trans (hu _)

theorem curlMap_scalar (u : SmoothField) :
    curlMap (realize 1 u) = scalar 0 (ofSmooth 0 (RealCurl.field u)) := by
  have he : SmoothVorticity.curlNat 0 (realize 1 u) =
      realize 0 (RealCurl.field u) := (RealCurl.realize_field 0 u).symm
  change Complex.reCLM.compLp
    ((PeriodL2.pullback period_pos).symm (SmoothVorticity.curlNat 0 (realize 1 u)).val 0) = _
  rw [he]
  rfl

theorem curlMap_ae (u : SmoothField) :
    ∀ᵐ q ∂haar, curlMap (realize 1 u) q =
      planarCurl (lift (representativeField u)) (representative q) := by
  rw [curlMap_scalar, lift_representativeField]
  filter_upwards [scalar_ae 0 (ofSmooth 0 (RealCurl.field u)),
    physical_ofSmooth_ae 0 (RealCurl.field u) 0] with q hq hp
  rw [hq, hp, physical_curl]
  rfl

theorem transport_rep (u v : SmoothField) (q : Torus) :
    fderiv ℝ (planarCurl (lift (representativeField v))) (representative q)
      (representativeField u q) =
      LinearizedVorticity.scalarTransport u (planarCurl v) (period⁻¹ • representative q) := by
  have hc : planarCurl (lift (representativeField v)) =
      fun x => 1 * planarCurl v (period⁻¹ • x) := by
    rw [lift_representativeField]
    funext x
    rw [one_mul, physical_curl]
  have hr : toTorus (representative q) = q := by
    funext i
    fin_cases i <;> exact Quotient.out_eq _
  have hq := congrFun (lift_representativeField u) (representative q)
  rw [lift, hr, PeriodGeometry.rescale_apply] at hq
  rw [hc, hq, PeriodDifferential.fderiv_scalar_scale_apply
    ((planarCurl_contDiff (smooth v)).differentiable (by simp)), map_smul, smul_eq_mul,
    one_mul, ← mul_assoc, inv_mul_cancel₀ period_pos.ne', one_mul]
  rfl

theorem curlMap_mixed (u v : SmoothField)
    (hu : u ∈ solenoidalFields) (hv : v ∈ solenoidalFields) :
    ∀ᵐ q ∂haar, curlMap (realize 1 (mixed u v)) q =
      fderiv ℝ (planarCurl (lift (representativeField v))) (representative q)
        (representativeField u q) +
      fderiv ℝ (planarCurl (lift (representativeField u))) (representative q)
        (representativeField v q) := by
  filter_upwards [curlMap_ae (mixed u v)] with q hq
  rw [hq, lift_representativeField, physical_curl, transport_rep, transport_rep]
  exact LinearizedVorticity.planarCurl_projectedMixedPhysical u v
    (smooth u) (smooth v) (periodic u) (periodic v) hu hv _

end Planar.Linearised.Periodic.Return
