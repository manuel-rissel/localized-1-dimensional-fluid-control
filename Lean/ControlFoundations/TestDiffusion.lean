module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicData
public import FlowAnalysis.PeriodL2
public import FlowAnalysis.PeriodControl
public import FlowAnalysis.RoughWeakTimeIntegral

/-!
# Moving the Laplacian onto the test field

The normalized Haar pairing is preserved by the change of period. The
velocity and the negative Laplacian acquire opposite powers of the period,
so their pairing is unchanged. Symmetry on the unit torus then gives the
tested viscous term on the torus of period 2π.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TestDiffusion

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open PhysicalEnergyEvolution (real_inner_symm complex_real_inner_smul_left)
open RealSmoothSobolev (SmoothField smooth periodic realize)

attribute [local irreducible] TorusSobolev.HasOrder

theorem component_ae (v : PeriodGeometry.Field period) (i : Fin 2) :
    ∀ᵐ q ∂haar, PeriodL2.smooth period_pos v i q =
      (component ((v : Plane → Plane) (representative q)) i : ℂ) := by
  filter_upwards [PeriodL2.ofContinuous_component_ae period_pos
    (PeriodFourier.vectorQuotient period_pos v) i] with q hq
  apply hq.trans
  have he : PeriodGeometry.toTorus period (representative q) = q := by
    funext j
    fin_cases j <;> exact Quotient.out_eq _
  have h := PeriodFourier.vectorQuotient_toTorus period_pos v (representative q)
  rw [he] at h
  rw [h]
  fin_cases i <;> rfl

theorem pairing_smooth_right (u : L2) (v : PeriodGeometry.Field period) :
    pairing u (PeriodL2.smooth period_pos v) =
      ∑ i, ∫ q, (u i q).re * component ((v : Plane → Plane) (representative q)) i ∂haar := by
  unfold Registry.pairing
  erw [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [MeasureTheory.L2.inner_def]
  have h := integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (u i)
    (PeriodL2.smooth period_pos v i))
  simp only [RCLike.re_eq_complex_re] at h
  erw [← h]
  apply integral_congr_ae
  filter_upwards [component_ae v i] with q hq
  erw [hq]
  simp [RCLike.inner_apply,mul_comm]

private theorem scaled_pairing (u v : SmoothField) :
    pairing (PeriodL2.smooth period_pos
      (PeriodControl.laplacianField (PeriodGeometry.rescale period_pos u)))
      (PeriodL2.smooth period_pos (PeriodGeometry.rescale period_pos v)) =
    (inner ℂ (ViscousProfiles.viscousSobolev 0 u (smooth u) (periodic u)).val
      (realize 0 v).val).re := by
  have hA : PeriodFourier.realize period_pos 0
      (PeriodControl.laplacianField (PeriodGeometry.rescale period_pos u)) =
      period⁻¹ • ViscousProfiles.viscousSobolev 0 u (smooth u) (periodic u) := by
    change realize 0 (PeriodGeometry.pullback period_pos (PeriodControl.laplacianField
      (PeriodGeometry.rescale period_pos u))) = _
    rw [PeriodControl.pullback_laplacian_rescale, map_smul]
    rfl
  unfold Registry.pairing
  erw [← (PeriodL2.pullback period_pos).inner_map_map,
    PeriodL2.pullback_smooth period_pos _ 0, PeriodL2.pullback_smooth period_pos _ 0,
    hA, PeriodFourier.realize_rescale]
  change (inner ℂ (period⁻¹ • (ViscousProfiles.viscousSobolev 0 u
    (smooth u) (periodic u)).val) (period • (realize 0 v).val)).re = _
  erw [complex_real_inner_smul_left, real_inner_symm, complex_real_inner_smul_left,
    real_inner_symm, ← mul_assoc, inv_mul_cancel₀ period_pos.ne',one_mul]

theorem symmetric (u v : PeriodGeometry.Field period) :
    pairing (PeriodL2.smooth period_pos (PeriodControl.laplacianField v))
      (PeriodL2.smooth period_pos u) =
    pairing (PeriodL2.smooth period_pos (PeriodControl.laplacianField u))
      (PeriodL2.smooth period_pos v) := by
  obtain ⟨u,rfl⟩ := (PeriodGeometry.rescale period_pos).surjective u
  obtain ⟨v,rfl⟩ := (PeriodGeometry.rescale period_pos).surjective v
  rw [scaled_pairing, scaled_pairing]
  exact RoughWeakTimeIntegral.viscous_pair_symm v u

theorem identity (u v : PeriodGeometry.Field period) :
    Registry.diffusion (PeriodL2.smooth period_pos u) (PeriodGeometry.quotient period_pos v) =
      Registry.pairing (PeriodL2.smooth period_pos (PeriodControl.laplacianField u))
        (PeriodL2.smooth period_pos v) := by
  have he : lift (PeriodGeometry.quotient period_pos v) = (v : Plane → Plane) :=
    funext (PeriodGeometry.quotient_toTorus period_pos v)
  rw [← symmetric u v]
  refine Eq.trans ?_ (real_inner_symm _ _)
  exact (show Registry.diffusion (PeriodL2.smooth period_pos u) (PeriodGeometry.quotient period_pos v) =
    Registry.pairing (PeriodL2.smooth period_pos u)
      (PeriodL2.smooth period_pos (PeriodControl.laplacianField v)) from by
    erw [pairing_smooth_right]
    unfold Registry.diffusion
    rw [he]
    rfl)

end ControlFoundations.TestDiffusion
