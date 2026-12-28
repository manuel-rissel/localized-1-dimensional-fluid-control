module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import ScalarForcing.Main
public import ScalarForcing.Regular

/-!
# Continuous observations on the periodic Sobolev velocity space

This module adapts the terminal construction of `ControlFoundations.ForcedTerminal`
and the scalar reduction in `ScalarForcing.Reduction` (Apache-2.0). Here the observation is a continuous linear map on the
solenoidal subspace of the physical Sobolev space. It need not be bounded
in the energy norm. The Brouwer argument acts on the image of the space
of variations, so observations of the mean and dependent rows are allowed.

The evolution used here requires an L²-in-time H¹ force at orders zero and
one. At orders two and above it uses precisely the force regularity in §2.3.
-/

@[expose] public section
noncomputable section

namespace Planar.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open ControlFoundations.SobolevObservations (H forget variations inclusion inclusion_dense)
open ControlFoundations.ForcedEvolution (free_endpoint)
open ControlFoundations.PhysicalObservations (strong)
open scoped ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

private theorem zero_velocity : Velocity 0 := by
  constructor
  · intro i
    change ∀ᵐ q ∂haar, conj ((0 : Lp ℂ 2 haar) q) = (0 : Lp ℂ 2 haar) q
    filter_upwards [Lp.coeFn_zero ℂ 2 haar] with q hq
    simp only [hq,Pi.zero_apply,map_zero]
  · exact (ForceProjection.project_iff _).mp (map_zero ForceProjection.project)

private theorem scalar_velocity (a : ℝ) {u : L2} (hu : Velocity u) :
    Velocity (a • u) := by
  constructor
  · intro i
    have he : (fun q => (a • u) i q) =ᵐ[haar] (fun q => a • u i q) :=
      Lp.coeFn_smul a (u i)
    filter_upwards [he, hu.1 i] with q hq hreal
    simp only [hq, Complex.real_smul, map_mul, Complex.conj_ofReal, hreal]
  · apply (ForceProjection.project_iff _).mp
    exact ((ForceProjection.project.restrictScalars ℝ).map_smul a u).trans
      (congrArg (fun v : L2 => a • v) ((ForceProjection.project_iff _).mpr hu.2))

/-- The real, distributionally solenoidal part of Hʳ on the torus of
period 2π. There is no zero-mean constraint on this space. -/
def V (r : ℕ) : Submodule ℝ (H r) where
  carrier := {v | Velocity (forget r v)}
  zero_mem' := by
    change Velocity (forget r 0)
    rw [map_zero]
    exact zero_velocity
  add_mem' := by
    intro v w hv hw
    change Velocity (forget r (v + w))
    rw [map_add]
    have hv' : Velocity (forget r v) := hv
    have hw' : Velocity (forget r w) := hw
    simpa only [neg_one_smul, sub_neg_eq_add] using
      ForcedTerminal.velocity_sub hv' (scalar_velocity (-1) hw')
  smul_mem' := by
    intro a v hv
    change Velocity (forget r (a • v))
    rw [map_smul]
    exact scalar_velocity a hv

/-- A velocity in the physical L² classes admits an Hʳ solenoidal
representative exactly under the two membership conditions of §2.3. -/
theorem mem_V_iff (r : ℕ) (u : L2) :
    (∃ v : V r, forget r v.val = u) ↔ Velocity u ∧ MemHs r u := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.property, SobolevNorm.memHs r v.val⟩
  · rintro ⟨hu, hr⟩
    obtain ⟨z, rfl⟩ := (SobolevNorm.memHs_iff r _).mp hr
    exact ⟨⟨z, hu⟩, rfl⟩

/-- Extend each row in the Hʳ topology. No extension in L² is required. -/
theorem extend_observation {r k : ℕ} (L : V r →L[ℝ] (Fin k → ℝ)) :
    ∃ A : H r →L[ℝ] (Fin k → ℝ), ∀ v : V r, A v.val = L v := by
  have h : ∀ i : Fin k, ∃ B : H r →L[ℝ] ℝ, ∀ v : V r, B v.val = L v i := by
    intro i
    let row : V r →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).comp L
    obtain ⟨B, hB, _⟩ := exists_extension_norm_eq (V r) row
    exact ⟨B, fun v => hB v⟩
  choose B hB using h
  exact ⟨ContinuousLinearMap.pi B, fun v => funext fun i => hB i v⟩

/-- Simultaneous norm approximation and exact observations, including a
single smooth scalar control and the pressure and uniqueness conclusions. -/
def Steers {r k : ℕ} (W : C(Torus, Registry.Plane)) (ν T ε : ℝ)
    (f : ℝ → L2) (x : L2) (v : V r) (L : V r →L[ℝ] (Fin k → ℝ)) : Prop :=
  ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
    tsupport α ⊆ Ioo 0 T ∧
    ∃ u : ℝ → L2, ScalarForcing.FullSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
      ∃ y : V r, forget r y.val = u T ∧
        hsNorm r (u T - forget r v.val) < ε ∧ L y = L v

/-- Compact family correction, adapted from ControlFoundations.ForcedTerminal. -/
theorem match_compact {S X E : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : S →L[ℝ] X) (hi : DenseRange i)
    (P : X →L[ℝ] E) (A : Set X) (x : X) (ε : ℝ) (hε : 0 < ε)
    (hf : ∀ (L : Type) [TopologicalSpace L] [CompactSpace L] [T2Space L],
      ∀ W : C(L,S), ∀ η > 0, ∃ Z : C(L,X), (∀ p, Z p ∈ A) ∧ (∀ p, ‖Z p - i (W p)‖ < η)) :
    ∃ y ∈ A, ‖y - x‖ < ε ∧ P y = P x :=
  Projection.approximate_and_match i hi P A (fun _ _ => hf _) x ε hε

/-- The correction is performed on differences from the free endpoint.
The set of allowed differences is defined using actual controlled
solutions on the full time interval. -/
theorem steer_chart {ω : Set Torus} (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a)
    (hs : 10 * a < 1) (hl : ControlRegionGeometry.localizationSet z a ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω)
    {ν T ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hε : 0 < ε)
    {r k : ℕ} {f : ℝ → L2} (hf : PrescribedForce r T f)
    {x : L2} (hx : Velocity x) (v : V r)
    (hm : mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)))
    (L : V r →L[ℝ] (Fin k → ℝ)) :
    Steers (ScalarForcing.field z ha) ν T ε f x v L := by
  let G : Fin 2 → C(Torus, Registry.Plane) := fun _ => ScalarForcing.field z ha
  have hg : Profiles ω G := ScalarForcing.repeated_profiles z ha hl
  obtain ⟨u, hu, ⟨d⟩⟩ := DelayedBounds.construct hν hT hf hx
  have ht : T / 2 ∈ Ioc (0:ℝ) T := ⟨half_pos hT, (half_lt_self hT).le⟩
  obtain ⟨w, hw, hwe⟩ := d.continuous_phase hν (EnergyApproximation.memLp_data hf.1)
    (le_max_left _ _) ht
  let B := ForcedTerminal.observePhase (le_max_right 2 r) (w T)
  have hB : forget r B = u T := (ForcedTerminal.forget_phase _ _).trans
    (hwe T (right_mem_Icc.mpr ht.2))
  let target : variations r := ⟨v.val - B,
    ForcedTerminal.terminal_difference hg hT hf hu hB v.property hm⟩
  let attainable : Set (variations r) :=
    {q | ForcedReach.Reach G ν f 0 T x (forget r (B + q.val))}
  obtain ⟨A, hA⟩ := extend_observation L
  let P := A.domRestrict (variations r)
  have family : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ∀ W : C(K, strong (max 2 r)), ∀ η : ℝ, 0 < η →
        ∃ Z : C(K, variations r), (∀ p, Z p ∈ attainable) ∧
          ∀ p, ‖Z p - inclusion (le_max_right 2 r) (W p)‖ < η := by
    intro K _ _ _ W η hη
    obtain ⟨Z, hZ, hclose⟩ := ForcedTerminal.last_family hg hν hT hf hu w hw hwe W
      (fun b => TerminalSmoothing.energyShift_of_relates
        (ScalarForcing.family ScalarForcing.local_recovery (m := max 2 r) (by omega) hν hT (ForceCost.approximation hf)
          (free_endpoint hν hf) z ha hs b W)) η hη
    refine ⟨Z, fun p => ?_, hclose⟩
    obtain ⟨y, hy, he⟩ := hZ p
    change ForcedReach.Reach G ν f 0 T x (forget r
      (ForcedTerminal.observePhase (le_max_right 2 r) (w T) + (Z p : H r)))
    rw [he, ForcedTerminal.forget_phase]
    exact hy
  obtain ⟨q, hq, he, hp⟩ := match_compact
    (inclusion (le_max_right 2 r)) (inclusion_dense _) P attainable
    target (ε / period) (div_pos hε period_pos) family
  have hreach : ForcedReach.Reach G ν f 0 T x (forget r (B + q.val)) := hq
  obtain ⟨c, hc, U, hU, hfinal⟩ := hreach.at_zero
  unfold G at hU
  rw [ScalarForcing.collapse] at hU
  have hα : ContDiff ℝ (⊤ : ℕ∞) (c 0 + c 1) := (hc 0).1.add (hc 1).1
  have htotal := EnergyComparison.prescribed_add_profile hf (hg.1 0) hα.continuous
  have hy : Velocity (forget r (B + q.val)) := by
    rw [← hfinal]
    exact hU.solenoidal T (right_mem_Icc.mpr hT.le)
  let y : V r := ⟨B + q.val, hy⟩
  have hd : y.val - v.val = q.val - target.val := by
    change B + q.val - v.val = q.val - (v.val - B)
    abel
  refine ⟨c 0 + c 1, hα, (hc 0).2.1.add (hc 1).2.1,
    (tsupport_add (c 0) (c 1)).trans (union_subset (hc 0).2.2 (hc 1).2.2),
    U, ScalarForcing.full_solution hν hT htotal hU, y, hfinal.symm, ?_, ?_⟩
  · have hend : U T = forget r y.val := hfinal
    rw [hend, ← map_sub, SobolevObservations.hsNorm_eq, hd, mul_comm]
    exact (lt_div_iff₀ period_pos).mp he
  · rw [← hA y, ← hA v, ← sub_eq_zero, ← map_sub, hd, map_sub, sub_eq_zero]
    exact hp

/-- One profile chosen before the equation data and the observation.
The required spatial force order is max(2,r) − 1. -/
theorem periodic_control {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W : C(Torus, Registry.Plane), ScalarForcing.IsProfile ω W ∧
      ∀ ν T ε : ℝ, 0 < ν → 0 < T → 0 < ε → ∀ r k : ℕ,
      ∀ f : ℝ → L2, PrescribedForce r T f → ∀ x : L2, Velocity x →
      ∀ v : V r, mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
      ∀ L : V r →L[ℝ] (Fin k → ℝ), Steers W ν T ε f x v L := by
  let σ := PeriodGeometry.torusScale period_pos
  have hopen : IsOpen (σ ⁻¹' ω) := hω.preimage σ.continuous
  have hn : (σ ⁻¹' ω).Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨σ.symm p, by simpa only [mem_preimage, σ.apply_symm_apply] using hp⟩
  obtain ⟨z, a, ha, hs, hl⟩ := ControlRegionGeometry.exists_localized_scale hopen hn
  exact ⟨ScalarForcing.field z ha, ScalarForcing.profile z ha hs hl,
    fun _ _ _ hν hT hε _ _ _ hf _ hx v hm L => steer_chart z ha hs hl hν hT hε hf hx v hm L⟩

/-- Theorem 2.3 at every integer order r ≥ 2, with its stated spatial
regularity of the prescribed force and arbitrary Hʳ observations. -/
theorem theorem_2_3_ge_two {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W : C(Torus, Registry.Plane), ScalarForcing.IsProfile ω W ∧
      ∀ ν T ε : ℝ, 0 < ν → 0 < T → 0 < ε → ∀ r k : ℕ, 2 ≤ r →
      ∀ f : ℝ → L2, MemL2Hs (max 1 r - 1) T f →
        (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
      ∀ x : L2, Velocity x → ∀ v : V r,
      mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
      ∀ L : V r →L[ℝ] (Fin k → ℝ), Steers W ν T ε f x v L := by
  obtain ⟨W, hW, hc⟩ := periodic_control hω hne
  refine ⟨W, hW, ?_⟩
  intro ν T ε hν hT hε r k hr f hf hreal x hx v hm L
  have h1 : 1 ≤ r := le_trans (by decide : 1 ≤ (2 : ℕ)) hr
  have hforce : PrescribedForce r T f :=
    ⟨by simpa only [max_eq_right hr, max_eq_right h1] using hf, hreal⟩
  exact hc ν T ε hν hT hε r k f hforce x hx v hm L

end Planar.Periodic
