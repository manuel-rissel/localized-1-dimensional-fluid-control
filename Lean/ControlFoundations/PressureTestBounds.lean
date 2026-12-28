module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.WeakLimit
public import ControlFoundations.DistributionCancelBasic
public import ControlFoundations.DistributionRepresentation

/-!
# The full weak right hand side as a distribution on vector tests

All spatial integrals use probability Haar measure on the physical torus.
Test fields on the unit torus are transported by the same change of
period and amplitude as in the evolution. The estimates below are for
arbitrary L² states and loads. A quarter turn is included in the bound
to allow direct composition with the inverse curl in the pressure proof.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.MomentumPressure

open Set MeasureTheory FlowAnalysis Registry
open RealSmoothSobolev (SmoothField smooth periodic realize)
open DistributionCancel (rotate rotate_apply)
open GlobalVectorCalculus (quarterTurn)
open SobolevProduct (embeddingConstant embeddingConstant_nonneg)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

abbrev V := PeriodGeometry.Field period
abbrev scale := PeriodGeometry.rescale period_pos

def physical (F : SmoothField) : C(Torus, Plane) :=
  PeriodGeometry.quotient period_pos (scale F)

theorem lift_physical (F : SmoothField) : lift (physical F) = (scale F : Plane → Plane) :=
  funext (PeriodGeometry.quotient_toTorus period_pos (scale F))

theorem smooth_physical (F : SmoothField) : IsSmooth (physical F) := by
  rw [IsSmooth,lift_physical]
  exact PeriodGeometry.smooth _

theorem toL2_physical (F : SmoothField) :
    toL2 (physical F) = PeriodL2.smooth period_pos (scale F) :=
  EnergyRegistry.toL2_quotient (scale F)

/-- Linearity on arbitrary fields and a bound on the rotated field. -/
structure Estimate (f : SmoothField → ℝ) : Prop where
  add : ∀ F G, f (F+G) = f F + f G
  smul : ∀ (c : ℝ) F, f (c • F) = c * f F
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ F, ‖f (rotate F)‖ ≤ C * ‖realize 4 F‖

namespace Estimate
variable {f g : SmoothField → ℝ}

theorem plus (hf : Estimate f) (hg : Estimate g) : Estimate (fun F => f F + g F) := by
  refine ⟨fun F G => by rw [hf.add,hg.add]; ring,
    fun c F => by rw [hf.smul,hg.smul,mul_add],?_⟩
  obtain ⟨C,hC,h⟩ := hf.bound
  obtain ⟨D,hD,k⟩ := hg.bound
  refine ⟨C+D, add_nonneg hC hD, fun F => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h F) (k F))

theorem times (c : ℝ) (hf : Estimate f) : Estimate (fun F => c * f F) := by
  refine ⟨fun F G => by rw [hf.add,mul_add], fun a F => by rw [hf.smul]; ring, ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bound
  refine ⟨‖c‖*C, by positivity, fun F => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h F) (norm_nonneg _)

theorem sum (f : Fin 2 → SmoothField → ℝ) (h : ∀ i, Estimate (f i)) :
    Estimate (fun F => ∑ i, f i F) := by
  simp only [Fin.sum_univ_two]
  exact (h 0).plus (h 1)

end Estimate

private theorem quarter_norm (v : Plane) : ‖quarterTurn v‖ = ‖v‖ := by
  simp only [quarterTurn, Prod.norm_def, norm_neg, max_comm]

private def Controlled (W : SmoothField →ₗ[ℝ] V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : SmoothField) (x : Plane),
    ‖(W (rotate F) : Plane → Plane) x‖ ≤ C * ‖realize 4 F‖

private theorem control_field : Controlled scale.toLinearMap := by
  refine ⟨‖period‖ * embeddingConstant,
    mul_nonneg (norm_nonneg _) embeddingConstant_nonneg, fun F x => ?_⟩
  change ‖period • (rotate F : Plane → Plane) (period⁻¹ • x)‖ ≤ _
  rw [norm_smul,rotate_apply,quarter_norm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (PhysicalTrajectoryUniqueness.physical_norm_le_H2 F (smooth F) (periodic F) _).trans
    (mul_le_mul_of_nonneg_left (PhysicalFreeBounds.realize_norm_mono (show 2 ≤ 4 by decide) F)
      embeddingConstant_nonneg)

private def lap : SmoothField →ₗ[ℝ] V where
  toFun F := PeriodControl.laplacianField (scale F)
  map_add' F G := by
    rw [map_add]
    exact Subtype.ext (ViscousProfiles.negativeLaplacian_add
      (PeriodGeometry.smooth _) (PeriodGeometry.smooth _))
  map_smul' c F := by
    rw [map_smul]
    exact Subtype.ext (ViscousProfiles.negativeLaplacian_smul (PeriodGeometry.smooth _) c)

private theorem lap_rotate (F : SmoothField) (x : Plane) :
    ViscousProfiles.negativeLaplacian (rotate F) x =
      quarterTurn (ViscousProfiles.negativeLaplacian F x) := by
  apply Prod.ext
  · have h := congrFun (ViscousProfiles.scalarNegativeLaplacian_smul (smooth F).snd (-1)) x
    simp only [neg_one_mul] at h
    exact h
  · rfl

private theorem control_lap : Controlled lap := by
  have hE := embeddingConstant_nonneg
  refine ⟨‖period⁻¹‖ * (embeddingConstant * (4 * Real.pi ^ 2)), by positivity, fun F x => ?_⟩
  change ‖ViscousProfiles.negativeLaplacian (scale (rotate F)) x‖ ≤ _
  rw [PeriodDifferential.negativeLaplacian_rescale,norm_smul,lap_rotate,quarter_norm,
    mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (PhysicalTrajectoryUniqueness.physical_norm_le_H2 _
    (ViscousProfiles.negativeLaplacian_contDiff (smooth F))
    (ViscousProfiles.negativeLaplacian_periodic (periodic F)) _).trans
  exact mul_le_mul_of_nonneg_left
    (SobolevScale.norm_viscousSobolev_le 2 F (smooth F) (periodic F)) hE

private def diff (j : Fin 2) : SmoothField →ₗ[ℝ] V where
  toFun F := PeriodEnergyBalance.coordinateField (scale F) j
  map_add' F G := by
    rw [map_add]
    apply Subtype.ext
    funext x
    change (fderiv ℝ ((scale F : Plane → Plane) + (scale G : Plane → Plane)) x) _ = _
    rw [fderiv_add ((PeriodGeometry.smooth _).differentiable (by simp) x)
      ((PeriodGeometry.smooth _).differentiable (by simp) x)]
    rfl
  map_smul' c F := by
    rw [map_smul]
    apply Subtype.ext
    funext x
    change (fderiv ℝ (c • (scale F : Plane → Plane)) x) _ = _
    rw [fderiv_const_smul ((PeriodGeometry.smooth _).differentiable (by simp) x)]
    rfl

private theorem deriv_rotate (F : SmoothField) (x d : Plane) :
    fderiv ℝ (rotate F : Plane → Plane) x d =
    quarterTurn (fderiv ℝ (F : Plane → Plane) x d) := by
  have h := (LinearizedProjectionBounds.quarterTurnCLM.hasFDerivAt.comp x
    (((smooth F).differentiable (by simp) x).hasFDerivAt))
  exact congrArg (fun A : Plane →L[ℝ] Plane => A d) h.fderiv

private theorem control_diff (j : Fin 2) : Controlled (diff j) := by
  obtain ⟨C,hC,h⟩ := DistributionAction.derivative_bound 1
  let d := DistributionAffine2D.coordinateDirection j
  refine ⟨‖d‖ * C, by positivity, fun F x => ?_⟩
  change ‖fderiv ℝ (scale (rotate F) : Plane → Plane) x d‖ ≤ _
  rw [PeriodDifferential.fderiv_rescale,deriv_rotate,quarter_norm,mul_assoc,mul_comm ‖d‖]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg d)
  have h' := h F (period⁻¹ • x)
  rw [norm_iteratedFDeriv_one] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left
    (PhysicalFreeBounds.realize_norm_mono (show 2+1 ≤ 4 by decide) F) hC)

private theorem weighted (a : Torus → ℝ) (ha : Integrable a haar) (i : Fin 2)
    (W : SmoothField →ₗ[ℝ] V) (hW : Controlled W) :
    Estimate (fun F => ∫ q, a q * component ((W F : Plane → Plane) (representative q)) i ∂haar) := by
  let b (F : SmoothField) (q : Torus) := component ((W F : Plane → Plane) (representative q)) i
  have hbc (F : SmoothField) : Continuous (b F) := by
    rw [show b F = TestTransport.coord (W F) i from
      funext fun q => (TestTransport.coord_rep _ _ q).symm]
    exact TestTransport.coord_continuous _ _
  have hi (F : SmoothField) : Integrable (fun q => a q * b F q) haar := by
    obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn (hbc F).continuousOn
    exact ha.mul_bdd (hbc F).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => hK q (mem_univ q))
  change Estimate (fun F => ∫ q, a q * b F q ∂haar)
  constructor
  · intro F G
    rw [← integral_add (hi F) (hi G)]
    apply integral_congr_ae
    filter_upwards with q
    rw [← mul_add]
    unfold b
    rw [map_add]
    fin_cases i <;> rfl
  · intro c F
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    rw [mul_left_comm c]
    unfold b
    rw [map_smul]
    fin_cases i <;> rfl
  · obtain ⟨C,hC,h⟩ := hW
    refine ⟨(∫ q, ‖a q‖ ∂haar) * C, mul_nonneg (by positivity) hC, fun F => ?_⟩
    rw [mul_assoc,← integral_mul_const]
    apply norm_integral_le_of_norm_le (ha.norm.mul_const _)
    filter_upwards with q
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply le_trans _ (h F (representative q))
    fin_cases i
    · exact norm_fst_le _
    · exact norm_snd_le _

private theorem part_mem (u : L2) (i : Fin 2) : MemLp (fun q => (u i q).re) 2 haar :=
  Complex.reCLM.comp_memLp (u i)

theorem pairing_estimate (u : L2) :
    Estimate (fun F => pairing u (toL2 (physical F))) := by
  have he (F : SmoothField) : pairing u (toL2 (physical F)) =
      ∑ i, ∫ q, (u i q).re * component ((scale F : Plane → Plane) (representative q)) i ∂haar := by
    rw [toL2_physical,TestDiffusion.pairing_smooth_right]
  simp only [he]
  exact Estimate.sum _ fun i => weighted _ ((part_mem u i).integrable (by simp)) i _ control_field

theorem tested_estimate (ν : ℝ) (u h : L2) :
    Estimate (fun F => testedRHS ν u h (physical F)) := by
  have hd : Estimate (fun F => diffusion u (physical F)) := by
    simp only [diffusion,lift_physical]
    exact Estimate.sum _ fun i => weighted _ ((part_mem u i).integrable (by simp)) i _ control_lap
  have ht : Estimate (fun F => transport u (physical F)) := by
    simp only [transport,lift_physical]
    exact Estimate.sum _ fun i => Estimate.sum _ fun j =>
      weighted _ ((part_mem u i).integrable_mul (part_mem u j)) i (diff j) (control_diff j)
  simp only [testedRHS,sub_eq_add_neg,← neg_mul]
  exact ((pairing_estimate h).plus (hd.times (-ν))).plus ht

end ControlFoundations.MomentumPressure
