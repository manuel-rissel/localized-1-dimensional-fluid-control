module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SobolevNorm
public import FlowAnalysis.PeriodEnergySolution

/-!
# Dirichlet energy and the first Sobolev norm

All Fourier coefficients and the L² energy in this file are normalized by
the area of the torus. The square of the H¹ norm in the independent statement
includes the area factor. For the periodic trajectories the two expressions
for the viscous dissipation agree at every positive time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SobolevNorm

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry FourierLeray
open PeriodRealSobolev PeriodEnergyBalance

attribute [local irreducible] TorusSobolev.HasOrder

def modes (u : L2) : FourierL2 := TorusFourier.fourier (PeriodL2.pullback period_pos u)

theorem modes_apply (u : L2) (k : Frequency) :
    modes u k = PeriodL2.coefficient period_pos u k :=
  (PeriodL2.coefficient_pullback period_pos u k).symm

theorem modes_norm (u : L2) : ‖modes u‖ = ‖u‖ := by
  exact (TorusFourier.fourier.norm_map _).trans ((PeriodL2.pullback period_pos).norm_map u)

theorem modes_sq (u : L2) (k : ℤ × ℤ) :
    ‖modes u (frequency k)‖ ^ 2 = ∑ i : Fin 2, ‖coeff u k i‖ ^ 2 := by
  rw [modes_apply,PiLp.norm_sq_eq_of_L2]
  simp only [coefficient_eq]

theorem energy_sum (u : L2) : (∑' k, hsTerm 0 u k) = ‖u‖ ^ 2 := by
  have he : hsTerm 0 u = (fun k => ‖modes u k‖ ^ 2) ∘ frequency := by
    funext k
    simp only [hsTerm, pow_zero, one_mul, Function.comp_apply, modes_sq]
  rw [he]
  exact (frequency.tsum_eq (fun k => ‖modes u k‖ ^ 2)).trans
    ((FourierTranspose.norm_sq_eq_tsum _).symm.trans
      (congrArg (fun a : ℝ => a ^ 2) (modes_norm u)))

theorem memHs_zero (u : L2) : MemHs 0 u := by
  have he : hsTerm 0 u = (fun k => ‖modes u k‖ ^ 2) ∘ frequency := by
    funext k
    simp only [hsTerm, pow_zero, one_mul, Function.comp_apply, modes_sq]
  rw [MemHs,he]
  exact frequency.summable_iff.mpr (FourierTranspose.square_summable (modes u))

theorem hsNorm_zero (u : L2) : hsNorm 0 u = ordinaryL2Norm u := by
  rw [hsNorm,energy_sum,Real.sqrt_sq (norm_nonneg _),ordinaryL2Norm]

theorem hsNorm_one_sq {u : L2} (hu : MemHs 1 u) :
    hsNorm 1 u ^ 2 = period ^ 2 * (‖u‖ ^ 2 + Registry.dissipation u) := by
  have h₀ : Summable (hsTerm 0 u) := memHs_zero u
  have h₁ : Summable (hsTerm 1 u) := hu
  have hd : Registry.dissipation u = ∑' k, (hsTerm 1 u k - hsTerm 0 u k) := by
    apply tsum_congr
    intro k
    simp only [hsTerm, pow_one,pow_zero]
    ring
  have hnonneg : 0 ≤ ∑' k, hsTerm 1 u k := by
    apply tsum_nonneg
    intro k
    rw [term_eq]
    exact sq_nonneg _
  rw [hsNorm,mul_pow,Real.sq_sqrt hnonneg,hd,h₁.tsum_sub h₀,energy_sum,add_sub_cancel]

theorem dissipation_sum (u : L2) :
    Registry.dissipation u = ∑' k, squaredFrequency k * ‖modes u k‖ ^ 2 := by
  rw [← frequency.tsum_eq]
  apply tsum_congr
  intro k
  rw [modes_sq,squaredFrequency,Fin.sum_univ_two,Fin.sum_univ_two]
  rfl

theorem derivative_mode_sq (u : PeriodGeometry.Field period) (j : Fin 2) (k : Frequency) :
    ‖modes (PeriodL2.smooth period_pos (coordinateField u j)) k‖ ^ 2 =
      (k j : ℝ) ^ 2 * ‖modes (PeriodL2.smooth period_pos u) k‖ ^ 2 := by
  obtain ⟨v,rfl⟩ := (PeriodGeometry.rescale period_pos).surjective u
  unfold modes
  rw [coordinateL2_normalize,(PeriodGeometry.rescale period_pos).symm_apply_apply,
    PhysicalEnergy.coordinateL2_fourier, PeriodL2.pullback_smooth period_pos _ 0,
    PeriodFourier.realize_rescale]
  let w := (RealSmoothSobolev.realize 0 v).val
  change ‖TorusDerivatives.symbol k j • TorusFourier.fourier w k‖ ^ 2 =
    (k j : ℝ) ^ 2 * ‖TorusFourier.fourier (period • w) k‖ ^ 2
  have hf : TorusFourier.fourier (period • w) = period • TorusFourier.fourier w :=
    (TorusFourier.fourier.toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul period w
  have hs : ‖TorusDerivatives.symbol k j‖ = period * |(k j : ℝ)| :=
    FourierSobolevEnergy.derivativeSymbol_norm k j
  rw [hf, lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_smul, hs, Real.norm_eq_abs,
    abs_of_pos period_pos, mul_pow, mul_pow, sq_abs]
  ring

/-- Parseval for the sum of squares of the two physical derivatives. -/
theorem dissipation_smooth (u : PeriodGeometry.Field period) :
    Registry.dissipation (PeriodL2.smooth period_pos u) =
      ‖PeriodL2.smooth period_pos (coordinateField u 0)‖ ^ 2 +
      ‖PeriodL2.smooth period_pos (coordinateField u 1)‖ ^ 2 := by
  let V := fun j => modes (PeriodL2.smooth period_pos (coordinateField u j))
  have he (j : Fin 2) : ‖PeriodL2.smooth period_pos (coordinateField u j)‖ ^ 2 =
      ∑' k, ‖V j k‖ ^ 2 := by
    rw [← FourierTranspose.norm_sq_eq_tsum]
    exact congrArg (fun a : ℝ => a ^ 2) (modes_norm _).symm
  apply (dissipation_sum (PeriodL2.smooth period_pos u)).trans
  rw [he,he,← (FourierTranspose.square_summable (V 0)).tsum_add
    (FourierTranspose.square_summable (V 1))]
  apply tsum_congr
  intro k
  dsimp only [V]
  rw [derivative_mode_sq,derivative_mode_sq,squaredFrequency,Fin.sum_univ_two,add_mul]

end ControlFoundations.SobolevNorm
