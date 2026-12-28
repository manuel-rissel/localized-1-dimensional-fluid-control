module
public import SingleControl.AppendixEstimatesPeriodic

/-! Restriction to the scalar component in the real periodic Sobolev model. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Periodic
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Wall.Kinetic (Fourth ScalarLady scalar_lady Interior fourth_of_integral)
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b C M : ℝ} {Ω Γ : Set Plane}
local notation "μ" => volume.restrict (Icc a b)
open FlowAnalysis RealSmoothSobolev PhysicalSobolevLowering
open PhysicalEnergy (unitCell energyDensity physicalL2_norm_sq)
attribute [local irreducible] TorusSobolev.HasOrder
local notation "U" => volume.restrict unitCell

def scalar (v : Space 1) : Scalar unitCell := component unitCell 0 (value v)

def IsScalar (v : Space 1) := component unitCell 1 (value v) = 0

theorem scalar_norm {v : Space 1} (hv : IsScalar v) (p : ℝ≥0∞) :
    eLpNorm (⇑(scalar v)) p U = eLpNorm (⇑(value v)) p U := by
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  unfold IsScalar at hv
  filter_upwards [component_ae unitCell 0 (value v),component_ae unitCell 1 (value v),
    Lp.coeFn_zero ℝ 2 U] with x hx hy hz
  rw [hv,hz] at hy
  rw [scalar,hx,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two,← hy]
  simp

theorem scalar_bound {v : Space 1} (hv : IsScalar v) :
    Fourth unitCell (⇑(scalar v)) (factor * ‖scalar v‖ * ‖v‖) := by
  have h := bound v
  constructor
  · rw [MemLp,scalar_norm hv]
    exact h.mem
  · rw [scalar_norm hv,Lp.norm_def,scalar_norm hv,← Lp.norm_def]
    exact h.bound

theorem scalar_time (v : ℝ → Space 1) (hv : MemLp v 2 μ)
    (hs : ∀ᵐ t ∂μ, IsScalar (v t)) (hm : ∀ᵐ t ∂μ, ‖scalar (v t)‖ ≤ M) :
    FourthTime a b (fun t => scalar (v t)) ((factor*M)^2 * ∫ t in Icc a b, ‖v t‖^2) :=
  integrate_fourth nonneg
    (((component unitCell 0).continuous.comp value.continuous).comp_aestronglyMeasurable
      hv.aestronglyMeasurable)
    hm hv.norm (Eventually.of_forall fun _ => norm_nonneg _) (hs.mono fun _ ht => scalar_bound ht)

end SingleControl.AppendixEstimates.Periodic
