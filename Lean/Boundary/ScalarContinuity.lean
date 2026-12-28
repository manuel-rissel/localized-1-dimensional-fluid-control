module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.GradientSeries
public import Boundary.OrthogonalPath
public import Boundary.SpectralPower
public import Boundary.SpectralDirichlet

/-!
# Strong time continuity for the scalar Dirichlet evolution

Each mode has a continuous representative given by its integrated
equation. Testing these equations by the corresponding coefficients
gives a work identity for every finite sum. The gradient projections
converge strongly almost everywhere and are contractions, so dominated
convergence passes the work to the limit. Continuity of the total
energy then gives a continuous scalar path, including at both endpoints.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω : Set Plane} {T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

namespace ScalarEvolution
variable (m : DirichletModes Ω) (x : Scalar Ω) (A : ℝ → H Ω)

/-- The integrated equation at each time for one scalar mode. -/
def coeff (i : m.ι) (t : ℝ) : ℝ :=
  ⟪m.e i,x⟫_ℝ + ∫ r in (0:ℝ)..t, ⟪m.G i,A r⟫_ℝ

theorem continuous_coeff (hT : 0 ≤ T) (ha : MemLp A 2 τ) (i : m.ι) :
    ContinuousOn (coeff m x A i) (Icc 0 T) := by
  have hi : IntegrableOn (fun r => ⟪m.G i,A r⟫_ℝ) (Icc 0 T) :=
    (ha.const_inner (𝕜 := ℝ) (m.G i)).integrable (by norm_num)
  rw [← uIcc_of_le hT] at hi ⊢
  exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hi)

private theorem initial_squares :
    Tendsto (fun s : Finset m.ι => ∑ i ∈ s, (⟪m.e i,x⟫_ℝ)^2) atTop (𝓝 (‖x‖^2)) := by
  have hs : Tendsto (fun s : Finset m.ι => ∑ i ∈ s, ⟪m.e i,x⟫_ℝ • m.e i)
      atTop (𝓝 x) := m.scalar_expansion x
  refine (hs.norm.pow 2).congr ?_
  intro s
  rw [← real_inner_self_eq_norm_sq,m.e.orthonormal.inner_sum (fun i => ⟪m.e i,x⟫_ℝ)]
  simp [sq]

private theorem pairing {c : m.ι → ℝ} {z : Scalar Ω} (hs : HasSum (fun i => c i • m.e i) z)
    (i : m.ι) : ⟪m.e i,z⟫_ℝ = c i := by
  have he : Tendsto (fun s : Finset m.ι => ∑ j ∈ s, c j • m.e j) atTop (𝓝 z) := hs
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := m.e i)).inner he)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ({i} : Finset m.ι)] with s hs
  exact (m.e.orthonormal.inner_right_sum c (hs (Finset.mem_singleton_self i))).symm

private theorem work_integrable {G A : ℝ → H Ω} (hG : MemLp G 2 τ) (ha : MemLp A 2 τ) :
    IntegrableOn (fun r => ⟪G r,A r⟫_ℝ) (Icc 0 T) :=
  (hG.norm.integrable_mul ha.norm).mono'
    (hG.aestronglyMeasurable.inner ha.aestronglyMeasurable)
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)

set_option maxHeartbeats 1100000 in
private theorem energy (w : ℝ → Scalar Ω) (G : ℝ → H Ω)
    (hT : 0 ≤ T) (hG : MemLp G 2 τ) (ha : MemLp A 2 τ)
    (hg : ∀ᵐ t ∂τ, DirichletGraph (w t) (G t))
    (hm : ∀ i, ∀ᵐ t ∂τ, ⟪m.e i,w t⟫_ℝ = coeff m x A i t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun s : Finset m.ι => ∑ i ∈ s, (coeff m x A i t)^2) atTop
      (𝓝 (‖x‖^2 + 2 * ∫ r in (0:ℝ)..t, ⟪G r,A r⟫_ℝ)) := by
  have : Countable m.ι := m.countable
  let f (i : m.ι) (r : ℝ) := coeff m x A i r * ⟪m.G i,A r⟫_ℝ
  have hi (i : m.ι) : IntervalIntegrable (f i) volume 0 t := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hh : IntegrableOn (fun r => ⟪m.G i,A r⟫_ℝ) (Icc 0 T) :=
      (ha.const_inner (𝕜 := ℝ) (m.G i)).integrable (by norm_num)
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hh.mono_set hsub)).continuousOn_mul (by
        rw [uIcc_of_le ht.1]
        exact (continuous_coeff m x A hT ha i).mono hsub)
  have hpow (i : m.ι) : (coeff m x A i t)^2 = (⟪m.e i,x⟫_ℝ)^2 +
      2 * (∫ r in (0:ℝ)..t, f i r) := by
    have hp := FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinProblem.energy_primitive
      (u := coeff m x A i) (x := ⟪m.e i,x⟫_ℝ) (ha.const_inner (𝕜 := ℝ) (m.G i))
      (fun _ _ => rfl) ht
    simp only [Real.norm_eq_abs,sq_abs,Real.inner_apply] at hp
    exact sub_eq_iff_eq_add'.mp hp
  have hsum : Tendsto (fun s : Finset m.ι => ∫ r in (0:ℝ)..t, ∑ i ∈ s, f i r)
      atTop (𝓝 (∫ r in (0:ℝ)..t, ⟪G r,A r⟫_ℝ)) := by
    have hμ : volume.restrict (Ioc (0:ℝ) t) ≤ τ :=
      Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    have hh : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) t),
        HasSum (fun i => coeff m x A i r • m.G i) (G r) ∧
        ∀ s : Finset m.ι, ‖∑ i ∈ s, coeff m x A i r • m.G i‖ ≤ ‖G r‖ := by
      apply Filter.Eventually.filter_mono (ae_mono hμ)
      filter_upwards [hg,ae_all_iff.mpr hm] with r hr he
      simp_rw [← he]
      exact ⟨m.gradient_series hr,m.gradient_sum_le hr⟩
    have he (s : Finset m.ι) (r : ℝ) :
        ∑ i ∈ s, f i r = ⟪∑ i ∈ s, coeff m x A i r • m.G i,A r⟫_ℝ := by
      simp only [f,sum_inner,real_inner_smul_left]
    simp only [intervalIntegral.integral_of_le ht.1]
    apply tendsto_integral_filter_of_dominated_convergence (fun r => ‖G r‖ * ‖A r‖)
    · refine Eventually.of_forall fun s => (integrable_finsetSum s fun i _ => ?_).aestronglyMeasurable
      exact (hi i).1
    · refine Eventually.of_forall fun s => ?_
      filter_upwards [hh] with r hr
      rw [he]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hr.2 s) (norm_nonneg _))
    · exact (hG.norm.integrable_mul ha.norm).mono_measure hμ
    · filter_upwards [hh] with r hr
      have hd : Tendsto (fun s : Finset m.ι => ∑ i ∈ s, coeff m x A i r • m.G i)
          atTop (𝓝 (G r)) := hr.1
      simpa only [he] using hd.inner (𝕜 := ℝ) (tendsto_const_nhds (x := A r))
  refine ((initial_squares m x).add (hsum.const_mul 2)).congr ?_
  intro s
  simp_rw [hpow]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← intervalIntegral.integral_finsetSum (fun i _ => hi i)]

end ScalarEvolution

open ScalarEvolution

/-- The weak scalar solution has a strongly continuous representative
satisfying each modal equation and the exact energy identity at every time. -/
theorem scalar_continuity (m : DirichletModes Ω) (_ho : IsOpen Ω) (x : Scalar Ω)
    (w : ℝ → Scalar Ω) (G A : ℝ → H Ω)
    (hT : 0 ≤ T) (hG : MemLp G 2 τ) (ha : MemLp A 2 τ)
    (hg : ∀ᵐ t ∂τ, DirichletGraph (w t) (G t))
    (hm : ∀ i, ∀ᵐ t ∂τ, ⟪m.e i,w t⟫_ℝ =
      ⟪m.e i,x⟫_ℝ + ∫ r in (0:ℝ)..t, ⟪m.G i,A r⟫_ℝ) :
    ∃ z : ℝ → Scalar Ω, ContinuousOn z (Icc 0 T) ∧ z 0 = x ∧ z =ᵐ[τ] w ∧
      (∀ t ∈ Icc 0 T, ∀ i, ⟪m.e i,z t⟫_ℝ =
        ⟪m.e i,x⟫_ℝ + ∫ r in (0:ℝ)..t, ⟪m.G i,A r⟫_ℝ) ∧
      ∀ t ∈ Icc 0 T, ‖z t‖^2 = ‖x‖^2 + 2 * ∫ r in (0:ℝ)..t, ⟪G r,A r⟫_ℝ := by
  let E := fun t => ‖x‖^2 + 2 * ∫ r in (0:ℝ)..t, ⟪G r,A r⟫_ℝ
  have hc : ContinuousOn E (Icc 0 T) := by
    have hi := work_integrable hG ha
    rw [← uIcc_of_le hT] at hi ⊢
    exact continuousOn_const.add (continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval hi))
  obtain ⟨z,hz,hs⟩ := orthogonal_path _ m.e.orthonormal (coeff m x A)
    (continuous_coeff m x A hT ha) E hc (energy m x A w G hT hG ha hg hm)
  refine ⟨z,hz,?_,?_,fun t ht => pairing m (c := fun i => coeff m x A i t)
    (hs t ht).1,fun t ht => (hs t ht).2⟩
  · have hi := (hs 0 ⟨le_rfl,hT⟩).1
    simp only [coeff,intervalIntegral.integral_same,add_zero] at hi
    exact hi.unique (m.scalar_expansion x)
  · have : Countable m.ι := m.countable
    filter_upwards [ae_all_iff.mpr hm,ae_restrict_mem measurableSet_Icc] with t ht ht'
    have hv := m.scalar_expansion (w t)
    simp_rw [ht] at hv
    exact (hs t ht').1.unique hv

end LocalizedBoundary
