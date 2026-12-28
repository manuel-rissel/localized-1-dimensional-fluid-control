module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.ForcedEvolution

/-!
# The energy identity for finitely many velocity coefficients

The integrated mode equation defines a continuous scalar coefficient at
every time. Apply the energy rule to one such primitive, then use the
almost everywhere mode equation only inside the time integral. Summing
over a finite set gives the work tested against the strong projection.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

namespace Domain

variable (h : Domain Ω Γ) (m : DirichletModes Ω) (x : H Ω)
  (w : ℝ → X Ω) (D : ℝ → X Ω →L[ℝ] ℝ)

/-- The continuous representative of a single velocity mode. -/
def coeff (i : m.ι) (t : ℝ) : ℝ :=
  ⟪(m.velocity i).val,x⟫_ℝ + ∫ r in (0:ℝ)..t, D r (h.modeJet m i)

@[simp] theorem coeff_zero (i : m.ι) :
    h.coeff m x D i 0 = ⟪(m.velocity i).val,x⟫_ℝ := by
  rw [coeff,intervalIntegral.integral_same,add_zero]

private theorem eval_memLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V →L[ℝ] ℝ} (ha : MemLp A 2 τ) (v : V) :
    MemLp (fun t => A t v) 2 τ :=
  ha.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)

theorem mode_load_memLp (hd : MemLp D 2 τ) (i : m.ι) :
    MemLp (fun t => D t (h.modeJet m i)) 2 τ :=
  eval_memLp hd (h.modeJet m i)

theorem coeff_continuous (hd : MemLp D 2 τ) (i : m.ι) :
    ContinuousOn (h.coeff m x D i) (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · have hi : IntegrableOn (fun t => D t (h.modeJet m i)) (Icc 0 T) :=
      (h.mode_load_memLp m D hd i).integrable (by norm_num)
    rw [← uIcc_of_le hT] at hi ⊢
    exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hi)
  · rw [Icc_eq_empty hT]
    exact continuousOn_empty _

/-- Expansion in the strong space, with the physical L² coefficients. -/
theorem strongProjection_sum (s : Finset m.ι) (v : X Ω) :
    m.strongProjection h.curl_bijective s v =
      ∑ i ∈ s, ⟪(m.velocity i).val,val Ω v⟫_ℝ • h.modeJet m i := by
  apply val_injective h.isOpen
  rw [m.projection_velocity h.isOpen (h2_of_smooth h.isOpen h.bounded h.smooth),
    m.velocityProjection_apply,map_sum]
  simp only [map_smul,modeJet_val]

theorem coeff_power (hd : MemLp D 2 τ) (i : m.ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (h.coeff m x D i t)^2 = (⟪(m.velocity i).val,x⟫_ℝ)^2 +
      2 * (∫ r in (0:ℝ)..t, h.coeff m x D i r * D r (h.modeJet m i)) := by
  have hp := FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinProblem.energy_primitive
    (u := h.coeff m x D i) (x := ⟪(m.velocity i).val,x⟫_ℝ)
    (h.mode_load_memLp m D hd i) (fun _ _ => rfl) ht
  simp only [Real.norm_eq_abs,sq_abs,Real.inner_apply] at hp
  exact sub_eq_iff_eq_add'.mp hp

set_option maxHeartbeats 1200000 in
/-- Finite energy identity at every time. The derivative of the velocity
takes values in the dual of the strong space. -/
theorem spectral_power (hd : MemLp D 2 τ) (hw : MemLp w 2 τ)
    (hm : ∀ i, ∀ᵐ t ∂τ, ⟪(m.velocity i).val,val Ω (w t)⟫_ℝ = h.coeff m x D i t)
    (s : Finset m.ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∑ i ∈ s, (h.coeff m x D i t)^2) = (∑ i ∈ s, (⟪(m.velocity i).val,x⟫_ℝ)^2) +
      2 * (∫ r in (0:ℝ)..t, D r (m.strongProjection h.curl_bijective s (w r))) := by
  let f (i : m.ι) (r : ℝ) := ⟪(m.velocity i).val,val Ω (w r)⟫_ℝ * D r (h.modeJet m i)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi (i : m.ι) (_ : i ∈ s) : IntervalIntegrable (f i) volume 0 t := by
    have hu : MemLp (fun r => ⟪(m.velocity i).val,val Ω (w r)⟫_ℝ) 2 τ :=
      hw.continuousLinearMap_comp ((innerSL ℝ (m.velocity i).val).comp (val Ω))
    have hh : IntegrableOn (f i) (Icc 0 T) :=
      hu.integrable_mul (h.mode_load_memLp m D hd i)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hh.mono_set hsub)
  have hp (i : m.ι) : (h.coeff m x D i t)^2 = (⟪(m.velocity i).val,x⟫_ℝ)^2 +
      2 * (∫ r in (0:ℝ)..t, f i r) := by
    rw [h.coeff_power m x D hd i t ht]
    congr 2
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans hsub) (hm i)] with r hr
    exact congrArg (· * D r (h.modeJet m i)) hr.symm
  simp_rw [hp]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← intervalIntegral.integral_finsetSum hi]
  congr 2
  apply intervalIntegral.integral_congr
  intro r _
  simp only [h.strongProjection_sum m s (w r),map_sum,map_smul,smul_eq_mul,f]

end Domain
end LocalizedBoundary
