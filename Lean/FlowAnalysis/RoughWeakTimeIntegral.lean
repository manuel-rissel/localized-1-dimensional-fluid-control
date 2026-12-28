module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughPhysicalPressure
public import FlowAnalysis.PhysicalEnergyEvolution
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
# Time-integral identities for actual rough physical trajectories

Smooth solenoidal spatial observations of the actual continuous L2 state
have integrable derivatives up to the rough initial time. The bound uses
only the actual L2 state norm, the bounded force, and fixed derivatives of
the test field. The countable-exception fundamental theorem of calculus
then crosses the finite switching set. No standard solution existence,
uniqueness, energy-class identification, or time-integrability of the full
strong L2 right-hand side is assumed.
-/

noncomputable section

namespace FlowAnalysis.RoughWeakTimeIntegral

open Set Filter MeasureTheory RealSmoothSobolev TorusSobolev TorusFourier
open PhysicalStress PhysicalQuadratic PhysicalEnergy PhysicalEnergyEvolution
open PhysicalSobolevLowering CoreTransportSobolev ViscousProfiles
open TorusSmooth SobolevLens TorusLaplacian
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- A genuine continuous real linear L2 observation by a smooth physical field. -/
def testPair (φ : SmoothField) : Sobolev ((0 : ℕ) : ℝ) →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (((innerSL ℂ (realize 0 φ).val).comp
      (TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num))).restrictScalars ℝ)

@[simp] theorem testPair_apply (φ : SmoothField) (u : Sobolev ((0 : ℕ) : ℝ)) :
    testPair φ u = (inner ℂ (realize 0 φ).val u.val).re := rfl

theorem projected_transport_skew (u v φ : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0) :
    inner ℂ (projectedTransport 0 u v (smooth u) (smooth v) (periodic u) (periodic v)).val
        (realize 0 φ).val +
      inner ℂ (projectedTransport 0 u φ (smooth u) (smooth φ) (periodic u) (periodic φ)).val
        (realize 0 v).val = 0 := by
  have hsum : ∀ p, divergence ((v + φ : SmoothField) : Plane → Plane) p = 0 := by
    intro p
    rw [PhysicalPhaseSpace.divergence_add, hv, hφ, add_zero]
  have h := projectedTransport_inner_zero 0 u (v + φ) (smooth u) (smooth (v + φ))
    (periodic u) (periodic (v + φ)) hu hsum
  have he := projectedTransport_add_right 0 u v φ (smooth u) (smooth v) (smooth φ)
    (periodic u) (periodic v) (periodic φ)
  change projectedTransport 0 u (v + φ) (smooth u) (smooth (v + φ))
    (periodic u) (periodic (v + φ)) = _ at he
  rw [he] at h
  change inner ℂ (_ + _) (realize 0 (v + φ)).val = 0 at h
  rw [map_add] at h
  change inner ℂ (_ + _) ((realize 0 v).val + (realize 0 φ).val) = 0 at h
  simp only [realize_apply] at h ⊢
  rw [inner_add_left, inner_add_right, inner_add_right,
    projectedTransport_inner_zero 0 u v (smooth u) (smooth v) (periodic u) (periodic v) hu hv,
    projectedTransport_inner_zero 0 u φ (smooth u) (smooth φ) (periodic u) (periodic φ) hu hφ] at h
  simpa only [zero_add, add_zero] using h

/-- Moving the derivative onto a fixed solenoidal test bounds self convection
using only the actual L2 norm of the velocity. -/
theorem selfConvection_test_bound (u φ : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0) :
    |testPair φ (selfConvection 0 u (smooth u) (periodic u))| ≤
      2 * derivativeBound φ * ‖(realize 0 u).val‖ ^ 2 := by
  have hs := projected_transport_skew u u φ hu hu hφ
  have he : inner ℂ (selfConvection 0 u (smooth u) (periodic u)).val (realize 0 φ).val =
      -inner ℂ (projectedTransport 0 u φ (smooth u) (smooth φ) (periodic u) (periodic φ)).val
        (realize 0 u).val := eq_neg_of_add_eq_zero_left hs
  rw [testPair_apply, real_inner_symm, he, Complex.neg_re, abs_neg]
  change |(inner ℂ (leray (physicalL2 (transport u φ)
    (transport_contDiff (smooth u) (smooth φ)) (transport_periodic (periodic u) (periodic φ))))
      (physicalL2 u (smooth u) (periodic u))).re| ≤ _
  rw [leray_self_adjoint,
    TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero u (smooth u) (periodic u) hu]
  exact background_transport_energy_bound φ u (smooth φ) (smooth u) (periodic φ) (periodic u)

theorem viscous_pair_symm (u φ : SmoothField) :
    (inner ℂ (viscousSobolev 0 u (smooth u) (periodic u)).val (realize 0 φ).val).re =
      (inner ℂ (viscousSobolev 0 φ (smooth φ) (periodic φ)).val (realize 0 u).val).re := by
  simp only [viscousSobolev_eq_smooth, SmoothSobolev.ofSmoothVector_underlying,
    realize_underlying, negativeLaplacianSmooth_inner, Complex.add_re]
  rw [real_inner_symm (coordinateL2 _ 0) (coordinateL2 _ 0),
    real_inner_symm (coordinateL2 _ 1) (coordinateL2 _ 1)]

theorem viscous_test_bound (u φ : SmoothField) :
    |testPair φ (viscousSobolev 0 u (smooth u) (periodic u))| ≤
      ‖(viscousSobolev 0 φ (smooth φ) (periodic φ)).val‖ * ‖(realize 0 u).val‖ := by
  rw [testPair_apply, real_inner_symm, viscous_pair_symm]
  exact abs_real_inner_le_norm _ _

theorem projection_test_bound (f φ : SmoothField)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0) :
    |testPair φ (projection ((0 : ℕ) : ℝ) (realize 0 f))| ≤
      ‖(realize 0 φ).val‖ * ‖(realize 0 f).val‖ := by
  rw [testPair_apply]
  change |(inner ℂ (physicalL2 φ (smooth φ) (periodic φ))
    (leray (physicalL2 f (smooth f) (periodic f)))).re| ≤ _
  rw [← leray_self_adjoint,
    TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero φ (smooth φ) (periodic φ) hφ]
  exact abs_real_inner_le_norm _ _

/-- The tested physical NS derivative needs no positive Sobolev norm of u. -/
theorem rhs_test_bound (ν : ℝ) (u f φ : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0) :
    |testPair φ (PhysicalControlReachability.rhs 0 ν u f)| ≤
      ‖(realize 0 φ).val‖ * ‖(realize 0 f).val‖ +
        |ν| * (‖(viscousSobolev 0 φ (smooth φ) (periodic φ)).val‖ * ‖(realize 0 u).val‖) +
        2 * derivativeBound φ * ‖(realize 0 u).val‖ ^ 2 := by
  simp only [PhysicalControlReachability.rhs, map_sub, map_smul, smul_eq_mul]
  calc
    _ ≤ |testPair φ (projection ((0 : ℕ) : ℝ) (realize 0 f))| +
        |ν * testPair φ (viscousSobolev 0 u (smooth u) (periodic u))| +
        |testPair φ (selfConvection 0 u (smooth u) (periodic u))| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add
        (add_le_add (projection_test_bound f φ hφ)
          (mul_le_mul_of_nonneg_left (viscous_test_bound u φ) (abs_nonneg ν)))
        (selfConvection_test_bound u φ hu hφ)

section Trajectory

variable {r ν T : ℝ} {E : Submodule ℝ SmoothField}
  {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r}
  (w : RoughPhysicalTrajectories.Trajectory r ν E T x y)

/-- The physical projected right-hand side observed against a fixed test. -/
def testedRhs (φ : SmoothField) (t : ℝ) : ℝ :=
  testPair φ (PhysicalControlReachability.rhs 0 ν (w.smoothState t) (w.force t))

theorem test_hasDerivAt (φ : SmoothField) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hs : t ∉ w.switches) :
    HasDerivAt (fun q => testPair φ (w.state q)) (testedRhs w φ t) t :=
  (testPair φ).hasFDerivAt.comp_hasDerivAt t
    (RoughPhysicalTrajectories.state_hasDerivAt w ht hs)

theorem test_deriv_ae (φ : SmoothField) :
    deriv (fun q => testPair φ (w.state q)) =ᵐ[volume.restrict (Icc 0 T)] testedRhs w φ := by
  have hs : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ (w.switches : Set ℝ) :=
    w.switches.finite_toSet.countable.ae_notMem _
  have hz : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ ({0, T} : Set ℝ) :=
    (Set.toFinite _).countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Icc, hs, hz] with t ht hswitch hend
  have h0 : t ≠ 0 := by intro he; exact hend (by simp [he])
  have hT : t ≠ T := by intro he; exact hend (by simp [he])
  exact (test_hasDerivAt w φ
    ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 hT⟩ hswitch).deriv

/-- Integrability reaches time zero using the compact L2 bound of the actual
continuous state. No higher norm near the rough endpoint is required. -/
theorem testedRhs_integrableOn (φ : SmoothField)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0) :
    IntegrableOn (testedRhs w φ) (Icc 0 T) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    w.state_continuous.continuousOn
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hbM : ∀ t ∈ Icc 0 T, ‖w.state t‖ ≤ M :=
    fun t ht => (hM₀ t ht).trans (le_max_right _ _)
  obtain ⟨F, hF, hbF⟩ := w.force_bounded
  have hforce : ∀ t, ‖(realize 0 (w.force t)).val‖ ≤ F := by
    intro t
    calc
      _ = ‖(RealOrderPhysicalTrajectories.realizeReal r (w.force t)).val‖ := by
        rw [realize_underlying, RealOrderPhysicalTrajectories.realizeReal_underlying]
      _ ≤ ‖RealOrderPhysicalTrajectories.realizeReal r (w.force t)‖ :=
        underlying_norm_le w.order_nonneg _
      _ ≤ F := hbF t
  have hstate : ∀ t ∈ Ioo 0 T, ‖(realize 0 (w.smoothState t)).val‖ ≤ M := by
    intro t ht
    rw [w.state_matches t ht.1]
    exact (underlying_norm_le (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ)) _).trans
      (hbM t ⟨ht.1.le, ht.2.le⟩)
  let K := ‖(realize 0 φ).val‖ * F +
    |ν| * (‖(viscousSobolev 0 φ (smooth φ) (periodic φ)).val‖ * M) +
    2 * derivativeBound φ * M ^ 2
  have hD := derivativeBound_nonneg (φ : Plane → Plane) (smooth φ)
  have hbound : ∀ t ∈ Ioo 0 T, ‖testedRhs w φ t‖ ≤ K := by
    intro t ht
    rw [Real.norm_eq_abs]
    apply (rhs_test_bound ν (w.smoothState t) (w.force t) φ
      (w.state_divergence t ht.1) hφ).trans
    dsimp [K]
    gcongr
    · exact hforce t
    · exact hstate t ht
    · exact hstate t ht
  have hmeas : AEStronglyMeasurable (testedRhs w φ) (volume.restrict (Icc 0 T)) :=
    (aestronglyMeasurable_deriv (fun q => testPair φ (w.state q)) _).congr (test_deriv_ae w φ)
  have hconst : IntegrableOn (fun _ : ℝ => K) (Icc 0 T) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  apply hconst.mono' hmeas
  have hz : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ ({0, T} : Set ℝ) :=
    (Set.toFinite _).countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Icc, hz] with t ht hend
  have h0 : t ≠ 0 := by intro he; exact hend (by simp [he])
  have hT : t ≠ T := by intro he; exact hend (by simp [he])
  exact hbound t ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 hT⟩

theorem testedRhs_intervalIntegrable (φ : SmoothField)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0) :
    IntervalIntegrable (testedRhs w φ) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le w.duration_pos.le).mpr
    (testedRhs_integrableOn w φ hφ)

/-- Exact time-integral balance from the actual rough initial trace through
every finite switch, tested against every smooth solenoidal physical field. -/
theorem integral_testedRhs_eq (φ : SmoothField)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ q in (0 : ℝ)..t, testedRhs w φ q) = testPair φ (w.state t) - testPair φ x := by
  have hi : IntervalIntegrable (testedRhs w φ) volume 0 t :=
    (testedRhs_intervalIntegrable w φ hφ).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le w.duration_pos.le]
      exact Icc_subset_Icc le_rfl ht.2)
  have h := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun q => testPair φ (w.state q)) (testedRhs w φ) ht.1
    w.switches.finite_toSet.countable
    ((testPair φ).continuous.comp w.state_continuous).continuousOn
    (fun q hq => test_hasDerivAt w φ ⟨hq.1.1, lt_of_lt_of_le hq.1.2 ht.2⟩ hq.2) hi
  simpa only [w.initial] using h

/-- Distributional time balance for every separated C1 time test and smooth
solenoidal spatial test. Endpoint terms vanish explicitly, including at
the rough initial time; the finite switches create no jump measure. -/
theorem time_test_integral_zero (φ : SmoothField)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hη0 : η 0 = 0) (hηT : η T = 0) :
    (∫ t in (0 : ℝ)..T,
      deriv η t * testPair φ (w.state t) + η t * testedRhs w φ t) = 0 := by
  have hobs : Continuous (fun t => testPair φ (w.state t)) :=
    (testPair φ).continuous.comp w.state_continuous
  have hfirst : IntervalIntegrable
      (fun t => deriv η t * testPair φ (w.state t)) volume 0 T :=
    (hη.continuous_deriv_one.mul hobs).intervalIntegrable 0 T
  have hsecond : IntervalIntegrable (fun t => η t * testedRhs w φ t) volume 0 T :=
    (testedRhs_intervalIntegrable w φ hφ).continuousOn_mul hη.continuous.continuousOn
  have h := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => η t * testPair φ (w.state t))
    (fun t => deriv η t * testPair φ (w.state t) + η t * testedRhs w φ t)
    w.duration_pos.le w.switches.finite_toSet.countable
    (hη.continuous.mul hobs).continuousOn
    (fun t ht => (hη.differentiable_one t).hasDerivAt.mul
      (test_hasDerivAt w φ ht.1 ht.2)) (hfirst.add hsecond)
  simpa only [hη0, hηT, zero_mul, sub_zero] using h

end Trajectory

end FlowAnalysis.RoughWeakTimeIntegral
