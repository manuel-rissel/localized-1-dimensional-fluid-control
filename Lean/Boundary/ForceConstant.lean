module
public import Boundary.StabilityConstant

/-!
# Velocity comparison with two prescribed forces

The error may account for both the initial values and the force difference.
A common bound on kinetic energy and dissipation and a separate bound on
the reference vorticity suffice for the mixed estimate on a time subset.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.EnergyVelocity
open Set Spatial MeasureTheory Filter

variable {Ω : Set Plane} {ν T B C e : ℝ} {x y : H Ω} {F G : ℝ → H Ω}
  {J : Set ℝ} {Z : ℝ → ℝ}

theorem general_difference (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y G)
    (hT : 0 ≤ T) (hν : 0 < ν) (hJ : J ⊆ Icc 0 T)
    (hp : ∀ t ∈ Icc 0 T, ‖(a.U - b.U) t‖^2 +
      ν * (∫ r in (0:ℝ)..t, ‖curl Ω (a.w r - b.w r)‖^2) ≤ B * e)
    (hc : Function.Bijective (curl Ω)) (hZ : MemLp Z 2 (volume.restrict J))
    (hC : 0 ≤ C) (hB : 0 ≤ B) (he : 0 ≤ e) (hZ' : (∫ t in J, (Z t)^2) ≤ C) :
    Free.Difference J (max B C + ‖(reconstruction hc).toContinuousLinearMap‖^2 * (B/ν))
      e (a.w - b.w) Z := by
  have hd := a.dissipation_on b hT hν hJ (hp T ⟨hT,le_rfl⟩)
  apply Free.difference_of_bounds hc (hC.trans (le_max_right _ _)) he _
    ((a.energy.sub b.energy).mono_measure (Measure.restrict_mono_set _ hJ)) hd
    (div_nonneg hB hν.le) hZ (hZ'.trans (le_max_right _ _))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ (ae_restrict_mem measurableSet_Icc),
    ae_restrict_of_ae_restrict_of_subset hJ (a.difference_agrees b)] with t ht ha
  rw [← ha]
  have hn : 0 ≤ ∫ r in (0:ℝ)..t, ‖curl Ω (a.w r - b.w r)‖^2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  exact (le_add_of_nonneg_right (mul_nonneg hν.le hn)).trans
    ((hp t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he))

end LocalizedBoundary.EnergyVelocity
