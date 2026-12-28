module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PhysicalApproximation

/-!
# Exact observations of smooth solenoidal approximations

Let E be any finite-dimensional real subspace of the physical L² space.
Each real solenoidal target is the limit of smooth real solenoidal fields
with precisely its spatial mean and its orthogonal projection onto E.
No differentiability of the members of E is needed. This concerns smooth
targets for the control construction, not the reachable set.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PhysicalObservations

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev PhysicalPhaseSpace

attribute [local irreducible] TorusSobolev.HasOrder

/-- The spatial mean is the zeroth Fourier coefficient. -/
def meanMap : L2 →L[ℝ] FourierLeray.Coefficient :=
  ((lp.evalCLM ℂ (fun _ : FourierLeray.Frequency => FourierLeray.Coefficient) 2 0).comp
    (TorusFourier.fourier.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (PeriodL2.pullback period_pos).toContinuousLinearEquiv.toContinuousLinearMap)).restrictScalars ℝ

theorem meanMap_apply (u : L2) : meanMap u = PeriodL2.mean period_pos u := by
  exact (TorusFourier.fourier_zero_eq_mean (PeriodL2.pullback period_pos u)).trans
    (PeriodL2.mean_pullback period_pos u).symm

theorem meanMap_eq_iff (u v : L2) : meanMap u = meanMap v ↔ mean u = mean v := by
  rw [meanMap_apply,meanMap_apply]
  constructor
  · intro h
    funext i
    exact congrArg (fun p : FourierLeray.Coefficient => p i) h
  · intro h
    ext1 i
    exact congrFun h i

theorem variations_le_kernel : variations ≤ meanMap.ker := by
  apply regular.topologicalClosure_minimal _ meanMap.isClosed_ker
  intro u hu
  obtain ⟨v,_,hm,rfl⟩ := (mem_regular_iff _).mp hu
  change meanMap (physical v) = 0
  rw [meanMap_apply, physical, PeriodL2.mean_smooth_zero_iff,
    PeriodFourier.physicalMean_rescale,hm,smul_zero]

theorem mean_eq_of_sub_mem {u v : L2} (h : u-v ∈ variations) :
    mean u = mean v := by
  have hm : meanMap (u-v) = 0 := variations_le_kernel h
  rwa [map_sub,sub_eq_zero,meanMap_eq_iff] at hm

/-- Every constant observation vanishes on the parameter space, including
when that observation is a linear combination of the original tests. -/
theorem constant_observation (x : variations) (i : Fin 2) :
    pairing x (toL2 (Momentum.constantField (direction i))) = 0 := by
  have hm : meanMap x = 0 := variations_le_kernel x.property
  rw [meanMap_apply] at hm
  have hz : mean x i = 0 := congrArg (fun p : FourierLeray.Coefficient => p i) hm
  rw [Momentum.pairing_coordinate,hz,Complex.zero_re]

/-- A smooth approximation within the affine space of a given reference,
with the exact observation of the target. -/
theorem exact_regular_approximation (E : Submodule ℝ L2) [FiniteDimensional ℝ E]
    {u : L2} (hu : Velocity u) (b : SmoothField) (hb : b ∈ solenoidalFields)
    (hm : mean u = mean (physical b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : SmoothField, v ∈ solenoidalFields ∧ mean (physical v) = mean u ∧
      SameProjection E (physical v) u ∧ ordinaryL2Norm (physical v - u) < ε := by
  let x : variations := ⟨u - physical b, target_sub_mem hu b hb hm⟩
  let Q := (restricted E).rangeRestrict
  obtain ⟨R,hR⟩ := exists_correction 0 E
  have hr : ∀ p, Q (inclusion 0 (R p)) = p := fun p => Subtype.ext (hR p)
  obtain ⟨s,hs,he⟩ := Projection.regular_approximation (inclusion 0) (inclusion_dense 0)
    Q R hr x (ε / period) (div_pos hε period_pos)
  obtain ⟨w,hw,_,hwdef⟩ := (mem_strong_iff 0 s).mp s.property
  have hwphys : (inclusion 0 s : L2) = physical w := by
    change realization 0 (s : TorusSobolev.Sobolev _) = _
    rw [← hwdef,realization_realize]
  have heq : physical (b+w) - u = (inclusion 0 s : L2) - (x : L2) := by
    change physical (b+w) - u = (inclusion 0 s : L2) - (u-physical b)
    rw [hwphys,physical_add]
    abel
  refine ⟨b+w,solenoidalFields.add_mem hb hw,?_,?_,?_⟩
  · apply mean_eq_of_sub_mem
    rw [heq]
    exact variations.sub_mem (inclusion 0 s).property x.property
  · rw [sameProjection_iff,← sub_eq_zero,← map_sub,heq,map_sub,sub_eq_zero]
    exact congrArg Subtype.val hs
  · rw [ordinaryL2Norm,heq,mul_comm]
    exact (lt_div_iff₀ period_pos).mp he

def representativeField (v : SmoothField) : C(Torus,Plane) :=
  PeriodGeometry.quotient period_pos (PeriodGeometry.rescale period_pos v)

theorem lift_representativeField (v : SmoothField) :
    lift (representativeField v) = (PeriodGeometry.rescale period_pos v : Plane → Plane) := by
  funext x
  exact PeriodGeometry.quotient_toTorus period_pos _ x

theorem toL2_representativeField (v : SmoothField) :
    toL2 (representativeField v) = physical v := by
  let f := PeriodGeometry.rescale period_pos v
  ext1 i
  apply Lp.ext
  filter_upwards [Momentum.toL2_component_ae (representativeField v) i,
    PeriodL2.ofContinuous_component_ae period_pos (PeriodFourier.vectorQuotient period_pos f) i]
    with q hq hu
  apply hq.trans
  apply Eq.trans _ hu.symm
  change (component (PeriodGeometry.quotient period_pos f q) i : ℂ) =
    PeriodFourier.vectorQuotient period_pos f q i
  obtain ⟨p,rfl⟩ := PeriodGeometry.toTorus_surjective period q
  rw [PeriodGeometry.quotient_toTorus,PeriodFourier.vectorQuotient_toTorus]
  fin_cases i <;> rfl

/-- The approximation, mean and projection are all stated on the actual
torus. The test fields in E may be arbitrary L² classes. -/
theorem smooth_exact_observations (E : Submodule ℝ L2) [FiniteDimensional ℝ E]
    {u : L2} (hu : Velocity u) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : C(Torus,Plane), IsSmooth v ∧ (∀ x, divergence (lift v) x = 0) ∧
      mean (toL2 v) = mean u ∧ SameProjection E (toL2 v) u ∧
      ordinaryL2Norm (toL2 v - u) < ε := by
  obtain ⟨b,hb,hm,_⟩ := exists_same_mean u hu 1 zero_lt_one
  obtain ⟨v,hv,hm',hp,he⟩ := exact_regular_approximation E hu b hb hm ε hε
  refine ⟨representativeField v,?_,?_,?_⟩
  · rw [IsSmooth,lift_representativeField]
    exact PeriodGeometry.smooth _
  · intro x
    rw [lift_representativeField]
    change PhysicalStress.divergence (PeriodGeometry.rescale period_pos v) x = 0
    rw [PeriodDifferential.divergence_rescale]
    exact hv _
  · rw [toL2_representativeField]
    exact ⟨hm',hp,he⟩

end ControlFoundations.PhysicalObservations
