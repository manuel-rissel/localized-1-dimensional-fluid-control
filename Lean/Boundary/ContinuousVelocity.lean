module
public import Boundary.PowerLimit
public import Boundary.OrthogonalPath
public import Boundary.VelocitySeries
public import Boundary.SpectralPower

/-!
# Strong continuity at every time

Each partial energy satisfies the finite-dimensional work identity.
Strong convergence of the curl projections passes its right side to the
limit. The limiting power is integrable, so the sum of squared coefficients
is continuous even at time zero. Orthogonality now gives a continuous
velocity, with no change of the almost everywhere solution.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

namespace Domain
variable (h : Domain Ω Γ) (m : DirichletModes Ω) (x : H Ω) (hx : x ∈ Solenoidal Ω)
  (w : ℝ → X Ω) (D : ℝ → X Ω →L[ℝ] ℝ) 
  (hd : MemLp D 2 (volume.restrict (Icc (0:ℝ) T))) (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) T)))
include hx hd hw

theorem coefficient_energy
    (hm : ∀ i, ∀ᵐ t ∂τ, ⟪(m.velocity i).val,val Ω (w t)⟫_ℝ = h.coeff m x D i t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun s : Finset m.ι => ∑ i ∈ s, (h.coeff m x D i t)^2) atTop
      (𝓝 (‖x‖^2 + 2 * ∫ r in (0:ℝ)..t, D r (w r))) := by
  refine ((h.initial_squares m hx).add ((h.power_limit m w D hd hw t ht).const_mul 2)).congr ?_
  exact fun s => (h.spectral_power m x w D hd hw hm s t ht).symm

theorem trajectory_power (z : ℝ → H Ω)
    (hz : ∀ t ∈ Icc 0 T, z t ∈ Solenoidal Ω)
    (ha : z =ᵐ[τ] fun t => val Ω (w t))
    (hm : ∀ t ∈ Icc 0 T, ∀ i, ⟪(m.velocity i).val,z t⟫_ℝ = h.coeff m x D i t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖z t‖^2 = ‖x‖^2 + 2 * ∫ r in (0:ℝ)..t, D r (w r) := by
  have he := h.initial_squares m (hz t ht)
  simp_rw [hm t ht] at he
  refine tendsto_nhds_unique he (h.coefficient_energy m x hx w D hd hw ?_ t ht)
  intro i
  filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with r hr hr'
  rw [← hr,hm r hr']

set_option maxHeartbeats 900000 in
theorem continuous_velocity (hT : 0 ≤ T)
    (hm : ∀ i, ∀ᵐ t ∂τ, ⟪(m.velocity i).val,val Ω (w t)⟫_ℝ = h.coeff m x D i t) :
    ∃ z : ℝ → H Ω, ContinuousOn z (Icc 0 T) ∧ z 0 = x ∧
      (∀ t ∈ Icc 0 T, z t ∈ Solenoidal Ω) ∧ (z =ᵐ[τ] fun t => val Ω (w t)) ∧
      (∀ t ∈ Icc 0 T, ∀ i, ⟪(m.velocity i).val,z t⟫_ℝ = h.coeff m x D i t) ∧
      ∀ t ∈ Icc 0 T, ‖z t‖^2 = ‖x‖^2 + 2 * ∫ r in (0:ℝ)..t, D r (w r) := by
  let E := fun t => ‖x‖^2 + 2 * ∫ r in (0:ℝ)..t, D r (w r)
  have hc : ContinuousOn E (Icc 0 T) := by
    have hi : IntegrableOn (fun r => D r (w r)) (Icc 0 T) := power_integrable hd hw
    rw [← uIcc_of_le hT] at hi ⊢
    exact continuousOn_const.add (continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval hi))
  obtain ⟨z,hz,hs⟩ := orthogonal_path _ m.ambient_orthonormal (h.coeff m x D)
    (h.coeff_continuous m x D hd) E hc (h.coefficient_energy m x hx w D hd hw hm)
  refine ⟨z,hz,?_,?_,?_,fun t ht => m.series_pairing (c := fun i => h.coeff m x D i t)
    (hs t ht).1,fun t ht => (hs t ht).2⟩
  · have hi := (hs 0 ⟨le_rfl,hT⟩).1
    simp only [coeff_zero] at hi
    exact hi.unique (h.velocity_series m hx)
  · intro t ht
    apply (isClosed_solenoidal Ω).mem_of_tendsto (hs t ht).1
    exact Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (m.velocity i).property
  · have : Countable m.ι := m.countable
    filter_upwards [ae_all_iff.mpr hm,ae_restrict_mem measurableSet_Icc] with t ht ht'
    have hv := h.velocity_series m (val_mem Ω (w t))
    simp_rw [ht] at hv
    exact (hs t ht').1.unique hv

end Domain
end LocalizedBoundary
