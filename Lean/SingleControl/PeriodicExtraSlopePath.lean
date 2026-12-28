module
public import SingleControl.PeriodicExtraSlopeReference

/-! # Passage of the derivative estimate to paths in time -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev TorusSobolev
open PhysicalControlReachability (rhs)
open PhysicalDriftLipschitz (stokes convection)
open PhysicalTranslatedControl (transportField)
open PhysicalSobolevLowering (lowerNat_norm_le lowerNat_realize)
open ControlFoundations.ForcedHighCauchy (interaction_bound convectionBound convectionBound_nonneg)
open ControlFoundations.SobolevObservations (H forget)
open ControlFoundations.PhysicalObservations (physical realization realization_realize)
open ControlFoundations.EnergyApproximation (velocity drive)
open SingleControl.PeriodicQuantitative
open SingleControl.TorusEvolution (Path)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j k : ℕ} {ν T b M : ℝ}

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup Z] {c : ℝ}
local notation "τ" => volume.restrict (Icc b T)

private theorem path_sq (x y : Path X b T) :
    Integrable (fun t => ‖x t - y t‖^2) τ := by
  have h := (Lp.memLp x).sub (Lp.memLp y)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem slope_path_dist {x x' : Path X b T} {y y' : Path Y b T} {z z' : Path Z b T}
    (h : ∀ᵐ t ∂τ, dist (z t) (z' t) ≤ dist (x t) (x' t) + c * dist (y t) (y' t)) :
    dist z z' ^ 2 ≤ 2 * dist x x' ^ 2 + (2*c^2) * dist y y' ^ 2 := by
  rw [TorusEvolution.dist_sq,TorusEvolution.dist_sq,TorusEvolution.dist_sq,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((path_sq x x').const_mul _) ((path_sq y y').const_mul _)]
  apply integral_mono_ae (path_sq _ _) (((path_sq _ _).const_mul _).add
    ((path_sq _ _).const_mul _))
  filter_upwards [h] with t ht
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at ht
  simp only [Pi.add_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by
    linarith only [sq_nonneg (‖x t - x' t‖ - c * ‖y t - y' t‖)])

theorem slope_cauchy {x : ℕ → Path X b T} {y : ℕ → Path Y b T} {z : ℕ → Path Z b T}
    (hx : CauchySeq x) (hy : CauchySeq y)
    (h : ∀ᶠ p : ℕ × ℕ in atTop, ∀ᵐ t ∂τ,
      dist (z p.1 t) (z p.2 t) ≤ dist (x p.1 t) (x p.2 t) + c * dist (y p.1 t) (y p.2 t)) :
    CauchySeq z := by
  rw [cauchySeq_iff_tendsto,tendsto_uniformity_iff_dist_tendsto_zero] at hx hy ⊢
  have hv := (((hx.pow 2).const_mul 2).add ((hy.pow 2).const_mul (2*c^2))).sqrt
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,Real.sqrt_zero] at hv
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ hv
  filter_upwards [h] with p hp
  exact Real.le_sqrt_of_sq_le (slope_path_dist hp)

theorem slope_paths (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (hb : 0 ≤ b)
    (w : ℕ → Model ν T) :
    ∃ D : ℕ → Path (H j) b T,
      ∀ n, (D n : ℝ → H j) =ᵐ[τ] slopeField j (w n) := by
  have h (n : ℕ) : MemLp (slopeField j (w n)) 2 τ := by
    have hc := (slope_continuous hj hν (w n)).mono (Icc_subset_Icc_left (b := T) hb)
    exact (memLp_two_iff_integrable_sq_norm
      (hc.aestronglyMeasurable measurableSet_Icc)).mpr ((hc.norm.pow 2).integrableOn_compact
        isCompact_Icc)
  exact ⟨fun n => (h n).toLp _,fun n => (h n).coeFn_toLp⟩

end SingleControl.PeriodicExtra
