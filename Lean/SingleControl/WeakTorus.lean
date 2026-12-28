module
public import SingleControl.WeakTorusTests
public import Boundary.AllTests
public import Boundary.TimeIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Weak velocity equation for all periodic H¹ tests, with constants -/

@[expose] public noncomputable section
namespace SingleControl.WeakTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2} {y : ℝ → V1}

private theorem primitive_limit {g b p : ℝ → ℝ} {G P : ℕ → ℝ → ℝ}
    (hb : IntegrableOn b (Icc 0 T))
    (hG : ∀ n, IntegrableOn (G n) (Icc 0 T))
    (hB : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ n, ‖G n t‖ ≤ b t)
    (hl : ∀ᵐ t ∂volume.restrict (Icc 0 T), Tendsto (fun n => G n t) atTop (𝓝 (g t)))
    (hp : ∀ t, Tendsto (fun n => P n t) atTop (𝓝 (p t)))
    (he : ∀ n t, t ∈ Icc 0 T → P n t = P n 0 + ∫ s in (0:ℝ)..t, G n s) :
    IntegrableOn g (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, p t = p 0 + ∫ s in (0:ℝ)..t, g s := by
  constructor
  · refine Integrable.mono' hb
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hG n).aestronglyMeasurable) hl) ?_
    filter_upwards [hl,hB] with t ht ht'
    exact le_of_tendsto ht.norm (.of_forall ht')
  intro t ht
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [intervalIntegral.integral_of_le ht.1]
  apply tendsto_nhds_unique (hp t)
  have htend : Tendsto (fun n => ∫ s in Ioc 0 t, G n s) atTop (𝓝 (∫ s in Ioc 0 t, g s)) :=
    tendsto_integral_of_dominated_convergence b
      (fun n => (IntegrableOn.mono_set (hG n) hsub).aestronglyMeasurable)
      (hb.mono_set hsub) (fun n => ae_restrict_of_ae_restrict_of_subset hsub
        (hB.mono fun _ hs => hs n)) (ae_restrict_of_ae_restrict_of_subset hsub hl)
  exact ((hp 0).add htend).congr' (.of_forall fun n ↦ by
    dsimp only
    rw [he n t ht, intervalIntegral.integral_of_le ht.1])

/-- Stronger primitive version, for any energy-class representative. -/
theorem primitive_of_momentum (s : Registry.Momentum ν T u f) (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hr : Represents T u y) (v : V1) :
    IntegrableOn (fun t => rhs ν (y t) (f t) v) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, pairing (u t) v.val.val = pairing (u 0) v.val.val +
        ∫ r in (0:ℝ)..t, rhs ν (y r) (f r) v := by
  obtain ⟨a,ha,hl⟩ := dense v.val v.property
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ hl).exists_norm_le
  have he (n : ℕ) := s (test (a n)) (MomentumPressure.smooth_physical _)
    (smooth_divergence (ha n))
  refine primitive_limit
    (G := fun n t => testedRHS ν (u t) (f t) (test (a n)))
    (P := fun n t => pairing (u t) (toL2 (test (a n))))
    (p := fun t => pairing (u t) v.val.val)
    (envelope_integrable ν M hr hf) (fun n => (he n).1) ?_ ?_
    (fun t => pairing_limit (u t) v hl) (fun n => (he n).2)
  · filter_upwards [hr.2] with t ht
    rw [← ht]
    exact fun n => smooth_bound ν M (y t) (f t) (a n) (hM _ ⟨n,rfl⟩)
  · filter_upwards [hr.2] with t ht
    rw [← ht]
    exact rhs_limit ν (y t) v (f t) hl

/-- The integrated weak equation in the solution class. -/
theorem primitive (s : Solution ν T x f u) (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hr : Represents T u y) (v : V1) :
    IntegrableOn (fun t => rhs ν (y t) (f t) v) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, pairing (u t) v.val.val = pairing (u 0) v.val.val +
        ∫ r in (0:ℝ)..t, rhs ν (y r) (f r) v :=
  primitive_of_momentum s.momentum hf hr v

/-- Distributional form of the periodic equation, including tests of
nonzero mean. The scalar pairing uses normalized Haar measure throughout. -/
theorem distribution (s : Solution ν T x f u) (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hr : Represents T u y) (v : V1) (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hs : tsupport χ ⊆ Ioo 0 T) :
    (∫ t in Ioo 0 T, deriv χ t * pairing (u t) v.val.val + χ t *
      (pairing (f t) v.val.val - ν * curlPair (y t).val v.val + stress (y t) v)) = 0 :=
  LocalizedBoundary.primitive_time_test (f := fun t => pairing (u t) v.val.val)
    (primitive s hf hr v).1 (primitive s hf hr v).2 χ hχ hs

/-- One strongly measurable energy representative suffices for all spatial
and temporal tests, with the original initial velocity. -/
theorem weak_velocity (s : Solution ν T x f u) (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    u 0 = x ∧ ContinuousOn u (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, Velocity (u t)) ∧
    ∃ y : ℝ → V1, Represents T u y ∧ ∀ v : V1,
      IntegrableOn (fun t => rhs ν (y t) (f t) v) (Icc 0 T) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → tsupport χ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T, deriv χ t * pairing (u t) v.val.val + χ t *
        (pairing (f t) v.val.val - ν * curlPair (y t).val v.val + stress (y t) v)) = 0 := by
  obtain ⟨z,hz⟩ := representative_exists s
  exact ⟨s.initial,s.continuous,s.solenoidal,z,hz,fun v =>
    ⟨(primitive s hf hz v).1,distribution s hf hz v⟩⟩

/-- Testing every constant vector recovers the mean equation, with no
contribution from either viscosity or transport. -/
theorem constant_momentum (s : Solution ν T x f u)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (c : Registry.Plane) :
    ∀ t ∈ Icc 0 T, pairing (u t) (toL2 (ContinuousMap.const Torus c)) =
      pairing x (toL2 (ContinuousMap.const Torus c)) +
        ∫ r in (0:ℝ)..t, pairing (f r) (toL2 (ContinuousMap.const Torus c)) := by
  obtain ⟨v,hv,h⟩ := constant_test c
  obtain ⟨z,hz⟩ := representative_exists s
  have he (r : ℝ) : rhs ν (z r) (f r) v = pairing (f r) v.val.val := by
    rw [rhs,(h _).1,(h _).2,mul_zero,sub_zero,add_zero]
  simpa only [he,hv,s.initial] using (primitive s hf hz v).2

/-- In the energy class, smooth integrated tests and all H¹ tests in the
time-distribution sense are equivalent. Neither direction requires balance. -/
theorem momentum_iff (hT : 0 < T) (hc : ContinuousOn u (Icc 0 T))
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (hr : Represents T u y) :
    Registry.Momentum ν T u f ↔
      ∀ (v : V1) (χ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → tsupport χ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T, deriv χ t * pairing (u t) v.val.val + χ t * rhs ν (y t) (f t) v) = 0 := by
  constructor
  · intro hm v
    exact LocalizedBoundary.primitive_time_test (f := fun t => pairing (u t) v.val.val)
      (primitive_of_momentum hm hf hr v).1 (primitive_of_momentum hm hf hr v).2
  intro he φ hφ hd
  obtain ⟨v,hv,hh⟩ := smooth_test φ hφ hd
  have hi : IntegrableOn (fun t => testedRHS ν (u t) (f t) φ) (Icc 0 T) :=
    ((EnergyLimit.power_integrable hf (memLp_const (toL2 φ))).sub
      (((WeakLimit.continuous_diffusion φ hφ).comp_continuousOn hc).integrableOn_Icc.const_mul ν)).add
      (((WeakLimit.continuous_transport φ hφ).comp_continuousOn hc).integrableOn_Icc)
  refine ⟨hi,fun t ht => sub_eq_iff_eq_add'.mp ?_⟩
  have hp : ContinuousOn (fun t => pairing (u t) (toL2 φ)) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn (hc.inner (𝕜 := ℂ) continuousOn_const)
  refine LocalizedBoundary.time_increment hT hp hi ?_ t ht
  intro χ hχ _ hs
  refine Eq.trans (integral_congr_ae ?_) (he v χ hχ hs)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hr.2] with r hr'
  change (y r).val.val = u r at hr'
  simp only [rhs,testedRHS,hv,(hh _).1,(hh _).2,hr']

end SingleControl.WeakTorus
