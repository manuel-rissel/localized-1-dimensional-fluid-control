module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodEnergyBalance
public import FlowAnalysis.PeriodEnergySpace
public import FlowAnalysis.PeriodWeakDivergence
public import FlowAnalysis.RealSobolevReality

@[expose] public section

/-!
# An explicit weak time and energy certificate for the controlled trajectory

All fields of `IsEnergySolution` below are proved for the existing native
period-L trajectory.  They are not added hypotheses on the controllability
construction.  The certificate includes the actual initial L2 trace,
reality and weak solenoidality, square-integrable physical forcing, weak
time identities with the initial term, and the exact ordinary-volume
energy balance with integrable physical gradient dissipation.
The same positive-time state belongs to the genuine Bochner space
L2([0,T];H1); no H1 temporal measurability premise is imposed.

The test formulation is stated for separated smooth spatial and C1 time
tests.  No uniqueness theorem or identification with an externally defined
Leray--Hopf/mild solution is asserted by the name of this certificate.
-/

noncomputable section

namespace FlowAnalysis.PeriodEnergySolution

open Set Filter MeasureTheory PeriodGeometry PeriodRealSobolev
open PeriodWeakTimeIntegral PeriodEnergyBalance
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

variable {L : ℝ} {hL : 0 < L} {r ν T : ℝ} {E : Submodule ℝ (Field L)}
  {x : Space hL ((0 : ℕ) : ℝ)} {y : Space hL r}
  (w : PeriodRoughTrajectories.Trajectory hL r ν E T x y)

theorem state_L2_continuous : Continuous (fun t => (w.state t).val) :=
  (inclusion hL ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp w.state_continuous

/-- The state belongs to the actual L-infinity-in-time L2 energy space. -/
theorem state_memLp_top : MemLp (fun t => (w.state t).val) ⊤
    (volume.restrict (Icc 0 T)) := by
  let : SecondCountableTopologyEither ℝ (PeriodL2.Space hL) := ⟨Or.inl inferInstance⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    (state_L2_continuous w).continuousOn
  apply memLp_top_of_bound (state_L2_continuous w).stronglyMeasurable.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hC t ht

/-- The H1 Bochner representative is almost everywhere the very same
physical L2 velocity, not an unrelated regularity witness. -/
theorem h1_matches_L2 :
    (fun t => (realize hL ((1 : ℕ) : ℝ) (w.smoothState t)).val)
      =ᵐ[volume.restrict (Icc 0 T)] (fun t => (w.state t).val) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (Set.countable_singleton (0 : ℝ)).ae_notMem (volume.restrict (Icc 0 T))] with t ht hn
  have htpos : 0 < t :=
    lt_of_le_of_ne ht.1 (Ne.symm (by simpa only [mem_singleton_iff] using hn))
  have hm := congrArg Subtype.val (w.state_matches t htpos)
  simpa only [realize_underlying] using hm

private theorem pullback_normalize (u : Space hL ((0 : ℕ) : ℝ)) :
    PeriodL2.pullback hL u.val = L • (normalize hL ((0 : ℕ) : ℝ) u).val := by
  have h := congrArg (fun z : TorusSobolev.Sobolev ((0 : ℕ) : ℝ) => z.val)
    (coordinate_rescale hL ((0 : ℕ) : ℝ) (normalize hL ((0 : ℕ) : ℝ) u))
  rw [rescale_normalize] at h
  exact h

/-- The actual rough initial state inherits reality from its smooth
positive-time representatives and its genuine L2 continuity. -/
theorem state_isReal {t : ℝ} (ht : 0 ≤ t) : PeriodL2.IsReal hL (w.state t).val := by
  have hc : Continuous (fun q => PeriodL2.pullback hL (w.state q).val) :=
    (PeriodL2.pullback hL).continuous.comp (state_L2_continuous w)
  have hclosed : IsClosed {q : ℝ | TorusReal.IsReal (PeriodL2.pullback hL (w.state q).val)} :=
    RealSobolevReality.isClosed_isReal.preimage hc
  have hpos : Ioi (0 : ℝ) ⊆ {q : ℝ | TorusReal.IsReal (PeriodL2.pullback hL (w.state q).val)} := by
    intro q hq
    change TorusReal.IsReal (PeriodL2.pullback hL (w.state q).val)
    rw [pullback_normalize]
    have hm := (normalizedTrajectory hL w).state_matches q hq
    change RealSmoothSobolev.realize 0 ((normalizedTrajectory hL w).smoothState q) =
      normalize hL ((0 : ℕ) : ℝ) (w.state q) at hm
    rw [← hm]
    exact PeriodL2.unit_isReal_smul L (RealSobolevReality.realize_isReal 0 _)
  have hsub := closure_minimal hpos hclosed
  rw [closure_Ioi] at hsub
  exact (PeriodL2.isReal_pullback_iff hL _).mp (hsub ht)

/-- Solenoidality at the rough initial time is a closed L2 consequence of
positive-time spatial divergence and the initial trace. -/
theorem state_isWeaklySolenoidal {t : ℝ} (ht : 0 ≤ t) :
    PeriodWeakDivergence.IsWeaklySolenoidal hL (w.state t).val := by
  have hc : Continuous (fun q => PeriodL2.pullback hL (w.state q).val) :=
    (PeriodL2.pullback hL).continuous.comp (state_L2_continuous w)
  have hclosed : IsClosed {q : ℝ |
      TorusWeakDivergence.IsWeaklySolenoidal (PeriodL2.pullback hL (w.state q).val)} :=
    WeakSolenoidalCharacterization.isClosed_isWeaklySolenoidal.preimage hc
  have hpos : Ioi (0 : ℝ) ⊆ {q : ℝ |
      TorusWeakDivergence.IsWeaklySolenoidal (PeriodL2.pullback hL (w.state q).val)} := by
    intro q hq
    change TorusWeakDivergence.IsWeaklySolenoidal (PeriodL2.pullback hL (w.state q).val)
    rw [pullback_normalize]
    have hm := (normalizedTrajectory hL w).state_matches q hq
    change RealSmoothSobolev.realize 0 ((normalizedTrajectory hL w).smoothState q) =
      normalize hL ((0 : ℕ) : ℝ) (w.state q) at hm
    rw [← hm]
    apply PeriodWeakDivergence.unit_isWeaklySolenoidal_smul
    apply TorusWeakDivergence.isWeaklySolenoidal_of_leray_eq_self
    exact TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero _
      (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _)
      ((normalizedTrajectory hL w).state_divergence q hq)
  have hsub := closure_minimal hpos hclosed
  rw [closure_Ioi] at hsub
  exact (PeriodWeakDivergence.isWeaklySolenoidal_pullback_iff hL _).mp (hsub ht)

/-- The literal physical force, before Leray projection, is measurable as
an actual native L2 field. -/
theorem force_L2_stronglyMeasurable :
    StronglyMeasurable (fun t => PeriodL2.smooth hL (w.force t)) := by
  have h := (inclusion hL r w.order_nonneg).continuous.comp_stronglyMeasurable
    w.force_measurable
  change StronglyMeasurable (fun t => (realize hL r (w.force t)).val) at h
  simpa only [realize_underlying] using h

theorem force_L2_bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t, ‖PeriodL2.smooth hL (w.force t)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := w.force_bounded
  refine ⟨C, hC, fun t => ?_⟩
  rw [← realize_underlying hL r]
  exact (underlying_norm_le hL w.order_nonneg _).trans (hb t)

/-- Measurability and the actual L2 bound imply all finite time Lp
integrability requirements, as well as essential boundedness. -/
theorem force_memLp (p : ENNReal) :
    MemLp (fun t => PeriodL2.smooth hL (w.force t)) p (volume.restrict (Icc 0 T)) := by
  obtain ⟨C, _, hb⟩ := force_L2_bounded w
  exact MemLp.of_bound (force_L2_stronglyMeasurable w).aestronglyMeasurable C
    (Filter.Eventually.of_forall hb)

/-- The actual physical force has finite L2-in-time, L2-in-space norm;
bounded measurable coefficients imply this without another PDE premise. -/
theorem force_square_integrable :
    IntegrableOn (fun t => ‖PeriodL2.smooth hL (w.force t)‖ ^ 2) (Icc 0 T) := by
  obtain ⟨C, hC, hb⟩ := force_L2_bounded w
  have hconst : IntegrableOn (fun _ : ℝ => C ^ 2) (Icc 0 T) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  apply hconst.mono' ((force_L2_stronglyMeasurable w).norm.pow 2).aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2

theorem volume_test_hasDerivAt (φ : Field L) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hs : t ∉ w.switches) :
    HasDerivAt (fun q => volumeTestPair hL φ (w.state q)) (volumeTestedRhs w φ t) t := by
  simpa only [volumeTestPair_apply, volumeTestedRhs_apply] using
    (test_hasDerivAt w φ ht hs).const_mul (L ^ 2)

/-- Integration by parts includes the initial and terminal terms. In
particular the test need not vanish at the rough initial time. -/
theorem time_test_boundary (φ : Field L)
    (hφ : ∀ p, PhysicalStress.divergence (φ : Plane → Plane) p = 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) :
    (∫ t in (0 : ℝ)..T, deriv η t * volumeTestPair hL φ (w.state t) +
      η t * volumeTestedRhs w φ t) =
        η T * volumeTestPair hL φ (w.state T) - η 0 * volumeTestPair hL φ x := by
  have hobs : Continuous (fun t => volumeTestPair hL φ (w.state t)) :=
    (volumeTestPair hL φ).continuous.comp w.state_continuous
  have hfirst : IntervalIntegrable
      (fun t => deriv η t * volumeTestPair hL φ (w.state t)) volume 0 T :=
    (hη.continuous_deriv_one.mul hobs).intervalIntegrable 0 T
  have hi : IntervalIntegrable (volumeTestedRhs w φ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le w.duration_pos.le).mpr
      (volumeTestedRhs_integrableOn w φ hφ)
  have hsecond : IntervalIntegrable (fun t => η t * volumeTestedRhs w φ t) volume 0 T :=
    hi.continuousOn_mul hη.continuous.continuousOn
  have h := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => η t * volumeTestPair hL φ (w.state t))
    (fun t => deriv η t * volumeTestPair hL φ (w.state t) + η t * volumeTestedRhs w φ t)
    w.duration_pos.le w.switches.finite_toSet.countable
    (hη.continuous.mul hobs).continuousOn
    (fun t ht => (hη.differentiable_one t).hasDerivAt.mul
      (volume_test_hasDerivAt w φ ht.1 ht.2)) (hfirst.add hsecond)
  simpa only [w.initial] using h

theorem time_test_initial (φ : Field L)
    (hφ : ∀ p, PhysicalStress.divergence (φ : Plane → Plane) p = 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηT : η T = 0) :
    (∫ t in (0 : ℝ)..T, deriv η t * volumeTestPair hL φ (w.state t) +
      η t * volumeTestedRhs w φ t) + η 0 * volumeTestPair hL φ x = 0 := by
  rw [time_test_boundary w φ hφ η hη, hηT, zero_mul]
  ring

/-- The weak equation holds between arbitrary times, including switches
and the initial time. -/
theorem weak_balance_between (φ : Field L)
    (hφ : ∀ p, PhysicalStress.divergence (φ : Plane → Plane) p = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    (∫ q in s..t, volumeTestedRhs w φ q) =
      volumeTestPair hL φ (w.state t) - volumeTestPair hL φ (w.state s) := by
  have hi : IntervalIntegrable (volumeTestedRhs w φ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le w.duration_pos.le).mpr
      (volumeTestedRhs_integrableOn w φ hφ)
  have his := hi.mono_set (show uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) T by
    rw [uIcc_of_le hs.1, uIcc_of_le w.duration_pos.le]
    exact Icc_subset_Icc le_rfl hs.2)
  have hit := hi.mono_set (show uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T by
    rw [uIcc_of_le ht.1, uIcc_of_le w.duration_pos.le]
    exact Icc_subset_Icc le_rfl ht.2)
  have hsum := intervalIntegral.integral_add_adjacent_intervals his (his.symm.trans hit)
  rw [integral_volumeTestedRhs_eq w φ hφ hs,
    integral_volumeTestedRhs_eq w φ hφ ht] at hsum
  linarith

/-- Exact energy equality on each subinterval, with no exception for a
switching time. The forcing and dissipation use ordinary spatial volume. -/
theorem energy_balance_between (hν : 0 ≤ ν) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    volumeEnergy w t + 2 * ν * (∫ q in s..t, volumeDissipation w q) =
      volumeEnergy w s + ∫ q in s..t, volumePower w q := by
  have hb₀ := volume_energy_balance w hν hs
  have hb₁ := volume_energy_balance w hν ht
  have hp := volumePower_intervalIntegrable w
  have hl := (viscousLoss_intervalIntegrable w hν).const_mul (L ^ 2)
  have hl' : IntervalIntegrable (fun q => 2 * ν * volumeDissipation w q) volume 0 T := by
    convert hl using 1
    funext q
    simp only [volumeDissipation]
    ring
  have hsubset (q : ℝ) (hq : q ∈ Icc 0 T) : uIcc (0 : ℝ) q ⊆ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le hq.1, uIcc_of_le w.duration_pos.le]
    exact Icc_subset_Icc le_rfl hq.2
  have hps := hp.mono_set (hsubset s hs)
  have hpt := hp.mono_set (hsubset t ht)
  have hls := hl'.mono_set (hsubset s hs)
  have hlt := hl'.mono_set (hsubset t ht)
  have hP := intervalIntegral.integral_add_adjacent_intervals hps (hps.symm.trans hpt)
  have hD := intervalIntegral.integral_add_adjacent_intervals hls (hls.symm.trans hlt)
  simp only [intervalIntegral.integral_const_mul] at hD
  linarith

/-- A transparent list of actual weak-time and energy properties of the
constructed state. It imposes no new assumption on the control theorem. -/
structure IsEnergySolution : Prop where
  continuous_L2 : Continuous (fun t => (w.state t).val)
  state_memLp_top : MemLp (fun t => (w.state t).val) ⊤ (volume.restrict (Icc 0 T))
  h1_memLp : MemLp (fun t => realize hL ((1 : ℕ) : ℝ) (w.smoothState t)) 2
    (volume.restrict (Icc 0 T))
  h1_matches_L2 : (fun t => (realize hL ((1 : ℕ) : ℝ) (w.smoothState t)).val)
    =ᵐ[volume.restrict (Icc 0 T)] (fun t => (w.state t).val)
  initial_L2 : (w.state 0).val = x.val
  real_state : ∀ t, 0 ≤ t → PeriodL2.IsReal hL (w.state t).val
  solenoidal_state : ∀ t, 0 ≤ t →
    PeriodWeakDivergence.IsWeaklySolenoidal hL (w.state t).val
  force_measurable_L2 : StronglyMeasurable (fun t => PeriodL2.smooth hL (w.force t))
  force_bounded_L2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖PeriodL2.smooth hL (w.force t)‖ ≤ C
  force_memLp_two : MemLp (fun t => PeriodL2.smooth hL (w.force t)) 2
    (volume.restrict (Icc 0 T))
  force_square_integrable :
    IntegrableOn (fun t => ‖PeriodL2.smooth hL (w.force t)‖ ^ 2) (Icc 0 T)
  weak_rhs_integrable : ∀ φ : Field L,
    (∀ p, PhysicalStress.divergence (φ : Plane → Plane) p = 0) →
    IntegrableOn (volumeTestedRhs w φ) (Icc 0 T)
  weak_balance : ∀ φ : Field L,
    (∀ p, PhysicalStress.divergence (φ : Plane → Plane) p = 0) →
    ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T →
      (∫ q in s..t, volumeTestedRhs w φ q) =
        volumeTestPair hL φ (w.state t) - volumeTestPair hL φ (w.state s)
  initial_time_test : ∀ φ : Field L,
    (∀ p, PhysicalStress.divergence (φ : Plane → Plane) p = 0) →
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η T = 0 →
      (∫ t in (0 : ℝ)..T, deriv η t * volumeTestPair hL φ (w.state t) +
        η t * volumeTestedRhs w φ t) + η 0 * volumeTestPair hL φ x = 0
  gradient_energy_integrable : IntegrableOn (volumeDissipation w) (Icc 0 T)
  energy_balance : ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T →
    volumeEnergy w t + 2 * ν * (∫ q in s..t, volumeDissipation w q) =
      volumeEnergy w s + ∫ q in s..t, volumePower w q

/-- Every existing trajectory has the certificate for positive viscosity.
In particular it is unnecessary to assume any time-integral or energy
property as an additional input of the controllability construction. -/
theorem isEnergySolution (hν : 0 < ν) : IsEnergySolution w where
  continuous_L2 := state_L2_continuous w
  state_memLp_top := state_memLp_top w
  h1_memLp := PeriodEnergySpace.h1_memLp w hν
  h1_matches_L2 := h1_matches_L2 w
  initial_L2 := congrArg Subtype.val w.initial
  real_state := fun _ ht => state_isReal w ht
  solenoidal_state := fun _ ht => state_isWeaklySolenoidal w ht
  force_measurable_L2 := force_L2_stronglyMeasurable w
  force_bounded_L2 := force_L2_bounded w
  force_memLp_two := force_memLp w 2
  force_square_integrable := force_square_integrable w
  weak_rhs_integrable := volumeTestedRhs_integrableOn w
  weak_balance := fun φ hφ _ _ hs ht => weak_balance_between w φ hφ hs ht
  initial_time_test := time_test_initial w
  gradient_energy_integrable :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le w.duration_pos.le).mp
      (volumeDissipation_intervalIntegrable w hν)
  energy_balance := fun _ _ hs ht => energy_balance_between w hν.le hs ht

end FlowAnalysis.PeriodEnergySolution
