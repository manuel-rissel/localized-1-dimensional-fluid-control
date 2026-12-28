module
public import SingleControl.AppendixEstimatesLady
public import ControlFoundations.ForcedEnergyEstimate

/-! The Euclidean velocity of a real periodic Sobolev field, evaluated
on the unit cell. No divergence or mean restriction is imposed. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Periodic
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Wall.Kinetic (Fourth ScalarLady scalar_lady Interior fourth_of_integral)
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b C M : ℝ} {Ω Γ : Set Plane}
open FlowAnalysis RealSmoothSobolev PhysicalSobolevLowering
open PhysicalEnergy (unitCell energyDensity physicalL2_norm_sq)
attribute [local irreducible] TorusSobolev.HasOrder
local notation "U" => volume.restrict unitCell

theorem sample_cont (v : SmoothField) : Continuous (fun p => vectorEquiv (v.val p)) :=
  vectorEquiv.continuous.comp (RealSmoothSobolev.smooth v).continuous

theorem sample_mem (v : SmoothField) : MemLp (fun p => vectorEquiv (v.val p)) 2 U :=
  (memLp_two_iff_integrable_sq_norm (sample_cont v).aestronglyMeasurable.restrict).mpr
    (((sample_cont v).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

def sample : SmoothField →ₗ[ℝ] H unitCell where
  toFun v := (sample_mem v).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (sample_mem (u+v)), MemLp.coeFn_toLp (sample_mem u),
      MemLp.coeFn_toLp (sample_mem v),
      Lp.coeFn_add ((sample_mem u).toLp _) ((sample_mem v).toLp _)] with p hp hu hv he
    change ((sample_mem (u+v)).toLp _) p = _
    rw [hp,he,Pi.add_apply,hu,hv]
    exact vectorEquiv.map_add _ _
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (sample_mem (c • u)),MemLp.coeFn_toLp (sample_mem u),
      Lp.coeFn_smul c ((sample_mem u).toLp _)] with p hp hu he
    change ((sample_mem (c • u)).toLp _) p = (c • (sample_mem u).toLp _ : H unitCell) p
    rw [hp,he,Pi.smul_apply,hu]
    exact vectorEquiv.map_smul _ _

theorem sample_square (v : SmoothField) :
    ∀ᵐ p ∂U, ‖sample v p‖^2 = energyDensity v p := by
  filter_upwards [MemLp.coeFn_toLp (sample_mem v)] with p hp
  change ‖((sample_mem v).toLp _) p‖^2 = _
  rw [hp,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  change ‖vector (v.val p) 0‖^2 + ‖vector (v.val p) 1‖^2 = _
  simp [vector,energyDensity]

theorem sample_norm (v : SmoothField) (m : ℕ) :
    ‖sample v‖ = ‖(realize m v).val‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Lp.norm_sq_eq_integral_norm_sq,
    integral_congr_ae (sample_square v),realize_underlying]
  exact (physicalL2_norm_sq v (RealSmoothSobolev.smooth v) (periodic v)).symm

theorem sample_bound (v : SmoothField) : ‖sample v‖ ≤ ‖realize 1 v‖ :=
  (sample_norm v 1).le.trans (TorusSobolev.underlying_norm_le (Nat.cast_nonneg _) _)

def onImage : smoothImage 1 →L[ℝ] H unitCell :=
  (sample.comp (smoothEquiv 1).symm.toLinearMap).mkContinuous 1 (fun v => by
    rw [one_mul]
    have h := sample_bound ((smoothEquiv 1).symm v)
    rw [← norm_ofSmooth,show ofSmooth 1 ((smoothEquiv 1).symm v) = inclusion 1 v
      from congrArg (inclusion 1) ((smoothEquiv 1).apply_symm_apply v),(inclusion 1).norm_map] at h
    exact h)

def value : Space 1 →L[ℝ] H unitCell :=
  onImage.extend (inclusion 1).toContinuousLinearMap

theorem value_smooth (v : SmoothField) : value (ofSmooth 1 v) = sample v := by
  have he := onImage.extend_eq (e := (inclusion 1).toContinuousLinearMap) (inclusion_dense 1)
    (inclusion 1).isometry.isUniformInducing (smoothEquiv 1 v)
  refine he.trans ?_
  change sample ((smoothEquiv 1).symm (smoothEquiv 1 v)) = _
  rw [LinearEquiv.symm_apply_apply]

end SingleControl.AppendixEstimates.Periodic
