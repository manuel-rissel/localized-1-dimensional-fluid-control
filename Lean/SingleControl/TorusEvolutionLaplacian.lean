module
public import SingleControl.TorusEvolutionPaths
public import FlowAnalysis.SobolevScale

/-! # The physical Laplacian in the varying viscosity estimate

The spatial period is 2π, hence its Fourier multiplier is −|k|². The
operator loses exactly two orders in the inhomogeneous Sobolev scale. -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open Planar.PeriodicData
open ControlFoundations.SobolevObservations (H forget)
attribute [local irreducible] TorusSobolev.HasOrder
variable {a b s t : ℝ}

open FourierLeray TorusSobolev SobolevScale PeriodRealSobolev

def symbol (k : Frequency) : ℂ := -(squaredFrequency k : ℂ)

theorem symbol_bound (j : ℕ) (k : Frequency) :
    sobolevWeight j k * ‖symbol k‖ ≤ 1 * sobolevWeight ((j+2:ℕ):ℝ) k := by
  rw [Nat.cast_add,Nat.cast_ofNat,sobolevWeight_add,sobolevWeight_two,
    one_mul,symbol,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (squaredFrequency_nonneg k)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sobolevWeight_pos _ _).le

theorem exists_laplacian (x : H (j+2)) :
    ∃ y : H j, ∀ k, PeriodL2.coefficient period_pos y.val k =
      symbol k • PeriodL2.coefficient period_pos x.val k := by
  let u := coordinate period_pos _ x
  let g := fun k => symbol k • TorusFourier.fourier u.val k
  let w := fun k => (sobolevWeight j k : ℂ) • g k
  have hw : Memℓp w 2 := by
    apply memℓp_gen
    apply Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
      (fun k => ?_) ((weighted _ u).property.summable (by norm_num))
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
    rw [weighted_apply,weighted_coefficient_norm]
    unfold g
    rw [weighted_coefficient_norm,norm_smul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using symbol_bound j k) (norm_nonneg _)
  obtain ⟨v,hv⟩ := weighted_surjective (Nat.cast_nonneg j) ⟨w,hw⟩
  refine ⟨(coordinate period_pos _).symm v,?_⟩
  intro k
  rw [PeriodL2.coefficient_pullback,PeriodL2.coefficient_pullback,
    ← coordinate_underlying period_pos (j:ℝ),LinearEquiv.apply_symm_apply,
    ← coordinate_underlying period_pos ((j+2:ℕ):ℝ) x]
  apply smul_right_injective Coefficient (show (sobolevWeight j k : ℂ) ≠ 0 by
    exact_mod_cast (sobolevWeight_pos _ _).ne')
  exact (weighted_apply _ v k).symm.trans (congrArg (fun a : FourierL2 => a k) hv)

def lap (x : H (j+2)) : H j := (exists_laplacian x).choose

theorem lap_coeff (x : H (j+2)) (k : Frequency) :
    PeriodL2.coefficient period_pos (lap x).val k =
      symbol k • PeriodL2.coefficient period_pos x.val k :=
  (exists_laplacian x).choose_spec k

theorem lap_norm (x : H (j+2)) : ‖lap x‖ ≤ 1 * ‖x‖ := by
  rw [norm_eq_coordinate,norm_eq_coordinate period_pos _ x]
  apply norm_le_of_multiplier _ _ symbol zero_le_one _ (symbol_bound j)
  intro k
  rw [coordinate_underlying,coordinate_underlying,← PeriodL2.coefficient_pullback,
    ← PeriodL2.coefficient_pullback,lap_coeff]

theorem coeff_injective {x y : H j} (h : ∀ k, PeriodL2.coefficient period_pos x.val k =
    PeriodL2.coefficient period_pos y.val k) : x = y := by
  apply Subtype.ext
  apply (PeriodL2.pullback period_pos).injective
  apply TorusFourier.fourier.injective
  apply lp.ext
  funext k
  rw [← PeriodL2.coefficient_pullback,← PeriodL2.coefficient_pullback,h]

theorem coeff_add (x y : H j) (k : Frequency) :
    PeriodL2.coefficient period_pos (x+y).val k =
      PeriodL2.coefficient period_pos x.val k + PeriodL2.coefficient period_pos y.val k := by
  change PeriodL2.coefficient period_pos (x.val + y.val) k = _
  simp only [PeriodL2.coefficient_pullback,map_add,lp.coeFn_add,Pi.add_apply]

theorem coeff_smul (c : ℂ) (x : H j) (k : Frequency) :
    PeriodL2.coefficient period_pos (c • x).val k =
      c • PeriodL2.coefficient period_pos x.val k := by
  change PeriodL2.coefficient period_pos (c • x.val) k = _
  simp only [PeriodL2.coefficient_pullback,map_smul,lp.coeFn_smul,Pi.smul_apply]

def lapLinear (j : ℕ) : H (j+2) →ₗ[ℂ] H j where
  toFun := lap
  map_add' x y := by
    apply coeff_injective
    intro k
    rw [lap_coeff,coeff_add,coeff_add,lap_coeff,lap_coeff,smul_add]
  map_smul' c x := by
    apply coeff_injective
    intro k
    rw [lap_coeff,coeff_smul,coeff_smul,lap_coeff,RingHom.id_apply,smul_comm]

def laplacian (j : ℕ) : H (j+2) →L[ℂ] H j :=
  (lapLinear j).mkContinuous 1 lap_norm

theorem laplacian_norm (j : ℕ) : ‖laplacian j‖ ≤ 1 :=
  (lapLinear j).mkContinuous_norm_le zero_le_one lap_norm

/-- The estimate for the additional difference force at order j + 1.
The mode equality holds on a common full-measure set for every frequency.
Both displayed norms use normalized spatial measure, hence multiplying
both sides by 2π gives the same estimate with ordinary area measure. -/
theorem viscosity_error (ν₁ ν₂ : ℝ) (u : Path (H (j+2)) a b) :
    ∃ G : Path (H j) a b, ‖G‖ ≤ |ν₁-ν₂| * ‖u‖ ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ k,
        PeriodL2.coefficient period_pos (G t).val k =
          (((ν₁-ν₂ : ℝ) : ℂ) * symbol k) • PeriodL2.coefficient period_pos (u t).val k := by
  let v := (laplacian j).compLp u
  refine ⟨((ν₁-ν₂ : ℝ) : ℂ) • v,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ((laplacian j).norm_compLp_le u).trans (mul_le_of_le_one_left (norm_nonneg _)
      (laplacian_norm j))
  filter_upwards [Lp.coeFn_smul ((ν₁-ν₂ : ℝ) : ℂ) v,(laplacian j).coeFn_compLp u] with t ht h
  intro k
  rw [ht,Pi.smul_apply,coeff_smul]
  change v t = lap (u t) at h
  rw [h,lap_coeff,smul_smul]

end SingleControl.TorusEvolution
