module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Descent
public import Planar.Linearised.Torus.PhysicalSpace
public import Planar.Linearised.Torus.SobolevMotion

/-! # Physical interpretation of the Sobolev pullback

The smooth pullback is initially defined in coordinates of period one.
We identify its continuous extension at each Sobolev order with actual
composition, in both components, on the physical quotient. This gives
compatibility with the real scalar transport in (A.17).
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Auxiliary

open MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth ofSmooth_dense)
set_option maxHeartbeats 700000

private theorem representative_lift (q : Torus) : toTorus (representative q) = q := by
  funext i
  fin_cases i <;> exact Quotient.out_eq _

private theorem unit_periodic (v : SmoothField) (x : Plane) :
    (v : Plane → Plane) (period⁻¹ • representative (toTorus x)) =
      (v : Plane → Plane) (period⁻¹ • x) := by
  obtain ⟨n, hn⟩ := lift_congr (representative_lift (toTorus x))
  rw [hn, smul_add, PeriodGeometry.inv_smul_shift period_pos, RealSmoothSobolev.periodic]

variable (A : Auxiliary) {S : ℝ} (hS : 0 ≤ S) (χ : C(Time S, ℝ)) (m : ℕ)
  (F : Flow S haar)
  (hl : ∀ t s x, F.Φ t s (toTorus x) = toTorus (A.B (χ t) (χ s) x))
include hl

/-- At every order the Sobolev operator agrees with pullback by the
inverse motion in each component of the physical periodic registry. -/
theorem spatial_formula (t s : Time S) (v : Space m) (i : Fin 2) :
    ⇑(physical m ((A.spatial hS χ m).op t s v) i) =ᵐ[haar]
      ⇑(physical m v i) ∘ F.Φ s t := by
  let Cφ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ (F.Φ s t) (F.area s t)
  have hi : Continuous (fun v => physical m v i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => Lp ℂ 2 haar) i).comp (physical m).continuous
  have he : physical m ((A.spatial hS χ m).op t s v) i = Cφ (physical m v i) := by
    refine (ofSmooth_dense m).induction_on v ?_ ?_
    · exact isClosed_eq (hi.comp ((A.spatial hS χ m).op t s).continuous)
        (Cφ.continuous.comp hi)
    · intro w
      obtain ⟨u, hu, hu'⟩ := A.spatial_smooth hS χ m t s w
      rw [hu]
      apply Lp.ext
      refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ (F.area s t)).symm
      filter_upwards [physical_ofSmooth_ae m u i,
        (F.area s t).quasiMeasurePreserving.ae (physical_ofSmooth_ae m w i)] with q hq hw
      simp only [Function.comp_apply, hq, hw]
      rw [hu', smul_inv_smul₀ period_pos.ne']
      have hs : F.Φ s t q = toTorus (A.B (χ s) (χ t) (representative q)) := by
        simpa only [representative_lift] using hl s t (representative q)
      rw [hs, unit_periodic]
  rw [he]
  exact Lp.coeFn_compMeasurePreserving _ (F.area s t)

/-- Consistency with the real scalar L² transport in (A.17). -/
theorem scalar_transport (t s : Time S) (v : Space m) :
    scalar m ((A.spatial hS χ m).op t s v) = F.transport.op t s (scalar m v) := by
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (F.formula t s _).symm
  filter_upwards [scalar_ae m ((A.spatial hS χ m).op t s v),
    A.spatial_formula hS χ m F hl t s v 0,
    (F.area s t).quasiMeasurePreserving.ae (scalar_ae m v)] with q hq hv hw
  simp only [Function.comp_apply, hq, hv, hw]

end Planar.Linearised.Periodic.Auxiliary
