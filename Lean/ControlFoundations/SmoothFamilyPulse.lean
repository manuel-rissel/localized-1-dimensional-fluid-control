module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothFamily
public import ControlFoundations.SmoothPulseContinuity

/-!
# Uniform direct control over compact families

A finite cover gives a common pulse duration for the entire parameter
space. Higher norms are used only at the finitely many centers of this
cover. Perturbations of the incoming family are measured in the chosen
Hᵐ topology, with no higher-order bound.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothFamily

open Set Metric Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalActuatorCoefficients SmoothPulseEstimate SmoothPulseContinuity
open PhysicalObservations (strong)
open FamilyPhysical (direction)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {ν T : ℝ} {m : ℕ}
    {g : Fin 2 → SmoothField}

theorem common_radius {X : Type*} [PseudoMetricSpace X] (U : C(K,X))
    (ρ : K → ℝ) (hρ : ∀ p, 0 < ρ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ p : K, ∃ q : K, η < ρ q / 2 ∧
      dist (U p) (U q) < min (ρ q / 2) ε := by
  let V := fun q => U ⁻¹' ball (U q) (min (ρ q / 2) ε)
  have ho : ∀ q, IsOpen (V q) := fun q => isOpen_ball.preimage U.continuous
  have hcover : (univ : Set K) ⊆ ⋃ q, V q :=
    fun p _ => mem_iUnion_of_mem p (mem_ball_self (lt_min (half_pos (hρ p)) hε))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V ho hcover
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ q ∈ s, η < ρ q / 2 :=
    (eventually_all_finset s).mpr (fun q _ => nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (hρ q))))
  obtain ⟨η,hη,hbound⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  refine ⟨η,hη,fun p => ?_⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hs (mem_univ p))
  obtain ⟨hq',hp⟩ := mem_iUnion.mp hq
  exact ⟨q,hbound q hq',hp⟩

set_option maxHeartbeats 800000 in
/-- Simultaneous direct shifts by both solenoidal actuators, with arbitrary
continuous parameter dependence of both amplitudes. -/
theorem direct (hν : 0 < ν) (hm : 4 ≤ m) (hg : ∀ i, g i ∈ solenoidalFields)
    (T : ℝ) (U : C(K,smoothStates m)) (b : C(K,Fin 2 → ℝ))
    (V : C(K,smoothStates m)) (hV : ∀ p, (V p).val = (U p).val + synthesis m g (b p)) :
    (evolution K hν m g T).Relates U V := by
  intro ε hε
  have he := half_pos hε
  have hc : Continuous (fun p => synthesis (m+4) g (b p)) :=
    ((synthesis (m+4) g).toContinuousLinearMap).continuous.comp b.continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hbound : ∀ p, ‖synthesis (m+4) g (b p)‖ ≤ max 0 M :=
    fun p => (hM p (mem_univ p)).trans (le_max_right _ _)
  choose v hv hvU using fun p => (mem_smoothStates_iff m _).mp (U p).property
  choose ρ hρ hclose using fun p => endpoint_close_near m hm g hν (v p) (hv p)
    (le_max_left 0 M) he
  obtain ⟨η,hη,hcover⟩ := common_radius U ρ hρ he
  refine ⟨η,hη,?_⟩
  intro t s _ _ hts hlen U' hU'
  let δ := s - t
  have hδ : 0 < δ := sub_pos.mpr hts
  choose u hu huU using fun p => (mem_smoothStates_iff m _).mp (U' p).property
  have huc : Continuous (fun p => realize m (u p)) :=
    (continuous_subtype_val.comp U'.continuous).congr (fun p => (huU p).symm)
  let D := ConstructedSmoothEvolution.smoothForce ν hν
  let f := fun p => ∑ i, b p i • g i
  let z := fun p => D.curve (u p) (family (f p) δ) δ
  have hz : ∀ p, z p ∈ solenoidalFields := fun p =>
    D.divergence (u p) (hu p) (family (f p) δ) δ hδ.le
  let Z : C(K,smoothStates m) :=
    ⟨fun p => FamilyPhysical.state m (z p) (hz p),
      (continuous_endpoint m hm g hν hδ u hu huc b b.continuous).subtype_mk _⟩
  refine ⟨Z,?_,(ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  · intro p
    have hstate : U' p = FamilyPhysical.state m (u p) (hu p) := Subtype.ext (huU p).symm
    rw [hstate]
    obtain ⟨w,hw⟩ := SmoothPulseEstimate.exists_trajectory m g hν hδ (u p) (hu p) (b p)
    have hd := coeff_contDiff δ (b p)
    have hs := coeff_tsupport hδ (b p)
    exact ⟨w,coeff δ (b p),SmoothGluing.admissible_of_continuous _ hd.continuous hs,hd,hs,hw⟩
  · intro p
    obtain ⟨q,hq,hpq⟩ := hcover p
    have hl : δ < ρ q := (hlen.trans hq).trans (half_lt_self (hρ q))
    have huq : ‖realize m (u p) - realize m (v q)‖ < ρ q := by
      rw [huU,hvU,← dist_eq_norm]
      have hx := ((ContinuousMap.dist_lt_iff hη).mp hU' p).trans hq
      have hy := hpq.trans_le (min_le_left _ _)
      exact (dist_triangle (U' p) (U p) (U q)).trans_lt
        ((add_lt_add hx hy).trans_eq (add_halves _))
    have hf : f p ∈ solenoidalFields :=
      solenoidalFields.sum_mem (fun i _ => solenoidalFields.smul_mem _ (hg i))
    have hzq := hclose q δ hδ hl (u p) (b p) (hu p) hf huq (hbound p)
    rw [hvU,← dist_eq_norm] at hzq
    change dist (realize m (z p)) (V p).val < ε
    rw [hV]
    refine (dist_triangle _ ((U q).val + synthesis m g (b p)) _).trans_lt ?_
    rw [dist_add_right,dist_comm (U q).val]
    exact (add_lt_add hzq (hpq.trans_le (min_le_right _ _))).trans_eq (add_halves _)

/-- Every fixed direction in the span is available with continuously
varying scalar amplitude. -/
theorem available_span (hν : 0 < ν) (hm : 4 ≤ m) (hg : ∀ i, g i ∈ solenoidalFields)
    (T : ℝ) (d : strong m) (hd : d.val ∈ realizedSpan m g) :
    Available (evolution K hν m g T) d := by
  obtain ⟨b,hb⟩ := hd
  intro U a
  apply direct hν hm hg T U (a • ContinuousMap.const K b)
  intro p
  change (U p).val + a p • d.val = (U p).val + synthesis m g (a p • b)
  rw [map_smul,hb]

end ControlFoundations.SmoothFamily
