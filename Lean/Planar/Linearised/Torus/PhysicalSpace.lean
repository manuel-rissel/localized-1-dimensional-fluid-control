module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Invariants
public import FlowAnalysis.RealSobolevDensity
public import FlowAnalysis.RealSobolevScale

/-! # Physical representatives of the real Fourier Sobolev spaces

Only the spatial coordinate is changed. In particular no amplitude
factor is introduced on either component of the field.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic
open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth)
set_option maxHeartbeats 1200000

def physical (m : ℕ) : Space m →L[ℝ] L2 :=
  ((PeriodL2.pullback period_pos).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).comp (RealSobolevScale.toL2 m)

theorem physical_continuous (m : ℕ) : Continuous (physical m) := (physical m).continuous

theorem physical_injective (m : ℕ) : Function.Injective (physical m) :=
  (PeriodL2.pullback period_pos).symm.injective.comp (RealSobolevScale.toL2_injective m)

theorem physical_pullback (m : ℕ) (v : Space m) :
    PeriodL2.pullback period_pos (physical m v) = v.val.val :=
  (PeriodL2.pullback period_pos).apply_symm_apply _

theorem physical_real (m : ℕ) (v : Space m) : IsReal (physical m v) := by
  apply (PeriodL2.isReal_pullback_iff period_pos _).mp
  rw [physical_pullback]
  exact RealSobolevReality.space_isReal m v

theorem physical_ofSmooth_ae (m : ℕ) (v : SmoothField) (i : Fin 2) :
    ∀ᵐ q ∂haar, physical m (ofSmooth m v) i q =
      (![ ((v : Plane → Plane) (period⁻¹ • representative q)).1,
          ((v : Plane → Plane) (period⁻¹ • representative q)).2] i : ℝ) := by
  let u : PeriodGeometry.Field period :=
    ⟨fun x => (v : Plane → Plane) (period⁻¹ • x),
      (RealSmoothSobolev.smooth v).comp (contDiff_const.fun_smul contDiff_id), by
        intro x n
        dsimp only
        rw [smul_add,PeriodGeometry.inv_smul_shift period_pos,RealSmoothSobolev.periodic]⟩
  have hv : PeriodGeometry.pullback period_pos u = v := by
    apply Subtype.ext
    funext p
    rw [PeriodGeometry.pullback_apply]
    exact congrArg (v : Plane → Plane) (inv_smul_smul₀ period_pos.ne' p)
  have he : physical m (ofSmooth m v) = PeriodL2.smooth period_pos u := by
    apply (PeriodL2.pullback period_pos).injective
    rw [physical_pullback,PeriodL2.pullback_smooth period_pos u m]
    change (RealSmoothSobolev.realize m v).val =
      (RealSmoothSobolev.realize m (PeriodGeometry.pullback period_pos u)).val
    rw [hv]
  rw [he]
  filter_upwards [PeriodL2.ofContinuous_component_ae period_pos
    (PeriodFourier.vectorQuotient period_pos u) i] with q hq
  have hr : PeriodGeometry.toTorus period (representative q) = q := by
    funext j
    fin_cases j <;> exact Quotient.out_eq _
  have ht := PeriodFourier.vectorQuotient_toTorus period_pos u (representative q)
  rw [hr] at ht
  refine hq.trans ?_
  rw [ht]
  fin_cases i <;> rfl

def scalar (m : ℕ) : Space m →L[ℝ] Scalar :=
  (Complex.reCLM.compLpL 2 haar).comp
    ((PiLp.proj 2 (fun _ : Fin 2 => Lp ℂ 2 haar) 0).comp (physical m))

theorem scalar_ae (m : ℕ) (v : Space m) :
    ∀ᵐ q ∂haar, scalar m v q = (physical m v 0 q).re :=
  Complex.reCLM.coeFn_compLp (physical m v 0)

end Planar.Linearised.Periodic
