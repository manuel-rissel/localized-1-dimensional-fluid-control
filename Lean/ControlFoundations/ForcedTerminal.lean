module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedSpace
public import ControlFoundations.ForcedRegularity
public import ControlFoundations.ForcedFlowPhysical
public import ControlFoundations.ForcedMean
public import ControlFoundations.ForceProjection
public import ControlFoundations.SobolevObservations
public import ControlFoundations.TerminalGapFamily
public import ControlFoundations.TerminalPolynomials

/-!
# Terminal approximation and exact observations with a prescribed force

The pulse family starts on the uncontrolled trajectory and ends before
the terminal time. A fixed free gap smooths the energy errors. The
physical mean balance places all terminal differences in the common
space on which the projection argument acts.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedTerminal

open Set Metric FlowAnalysis Registry ForcedEvolution ForcedReach
open PhysicalPhaseSpace RealSmoothSobolev SobolevObservations
open PhysicalObservations (strong physical realization)
open scoped ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 900000

variable {ν T : ℝ} {m r : ℕ} {f u : ℝ → L2}
    {x target : L2} {ω : Set Torus} {G : Fin 2 → C(Torus,Registry.Plane)}

def observePhase (hle : r ≤ m) : phase m →L[ℝ] H r :=
  (evaluate hle).comp (phase m).subtypeL

theorem forget_phase (hle : r ≤ m) (w : phase m) :
    forget r (observePhase hle w) = realization m w.val := by
  have hc : IsClosed {y | forget r (evaluate hle y) = realization m y} :=
    isClosed_eq ((forget r).continuous.comp (evaluate hle).continuous) (realization m).continuous
  have hs : (smoothStates m : Set _) ⊆ {y | forget r (evaluate hle y) = realization m y} := by
    intro y hy
    obtain ⟨v,_,rfl⟩ := (mem_smoothStates_iff m y).mp hy
    change forget r (evaluate hle (realize m v)) = _
    rw [evaluate_realize,forget_field,PhysicalObservations.realization_realize]
  exact closure_minimal hs hc w.property

theorem velocity_sub {v w : L2} (hv : Velocity v) (hw : Velocity w) : Velocity (v-w) := by
  constructor
  · intro i
    rw [PiLp.sub_apply]
    filter_upwards [hv.1 i,hw.1 i,MeasureTheory.Lp.coeFn_sub (v i) (w i)] with q h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,map_sub,h₁,h₂]
  · apply (ForceProjection.project_iff _).mp
    rw [map_sub,(ForceProjection.project_iff _).mpr hv.2,
      (ForceProjection.project_iff _).mpr hw.2]

/-- Both velocities may have only the terminal Sobolev regularity. -/
theorem difference_mem {v w : H r} (hv : Velocity (forget r v)) (hw : Velocity (forget r w))
    (hm : mean (forget r v) = mean (forget r w)) : v-w ∈ variations r := by
  have hd : Velocity (forget r (v-w)) := by rw [map_sub]; exact velocity_sub hv hw
  have he : mean (forget r (v-w)) = mean (physical 0) := by
    rw [← ForcedMean.meanCLM_apply, ← ForcedMean.meanCLM_apply,
      ← PhysicalObservations.realization_realize 0 0, map_zero, map_zero,
      map_zero, map_sub, map_sub, sub_eq_zero, ForcedMean.meanCLM_apply,
      ForcedMean.meanCLM_apply]
    exact hm
  simpa only [map_zero,sub_zero] using
    (target_sub_mem (u := v-w) hd 0 solenoidalFields.zero_mem he)

theorem terminal_difference (hg : Profiles ω G) (hT : 0 < T)
    (hf : PrescribedForce r T f) (hu : Solution ν T x f u)
    {b : H r} (hb : forget r b = u T) {z : H r}
    (hz : Velocity (forget r z))
    (hm : mean (forget r z) = mean x + (∫ t in (0:ℝ)..T, mean (f t))) :
    z - b ∈ variations r := by
  have h : Solution ν T x (totalForce f G 0) u := by
    have h0 : totalForce f G 0 = f := by funext t; simp [totalForce,forcing]
    rwa [h0]
  have ht : T ∈ Icc (0:ℝ) T := right_mem_Icc.mpr hT.le
  exact difference_mem hz (hb.symm ▸ hu.solenoidal T ht)
    (hm.trans (by rw [hb]; exact (ForcedMean.balance hg hf h ht).symm))

/-- Use the same three time intervals for the whole compact family.
The controlled middle interval is followed by a positive free gap. -/
theorem last_family (hg : Profiles ω G) (hν : 0 < ν) (hT : 0 < T)
    (hf : PrescribedForce r T f) (hu : Solution ν T x f u)
    (w : ℝ → phase (max 2 r)) (hw : ContinuousOn w (Icc (T/2) T))
    (hwe : ∀ t ∈ Icc (T/2) T, realization (max 2 r) (w t).val = u t)
    {K : Type} [TopologicalSpace K] [CompactSpace K] (W : C(K,strong (max 2 r)))
    (hrel : ∀ b : phase (max 2 r), TerminalSmoothing.EnergyShift
      (evolution K G (max 2 r) ν T f (free_endpoint hν hf))
      (ContinuousMap.const K b) (ContinuousMap.const K b +
        ContinuousLinearMap.compLeftContinuous ℝ K (ForcedSpace.direction (max 2 r)) W))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : C(K,variations r), (∀ p, ∃ y : phase (max 2 r),
      Reach G ν f 0 T x (realization (max 2 r) y.val) ∧
      observePhase (le_max_right 2 r) (w T) + (Z p : H r) =
        observePhase (le_max_right 2 r) y) ∧
      ∀ p, ‖Z p - inclusion (le_max_right 2 r) (W p)‖ < ε := by
  let L := observePhase (le_max_right 2 r)
  let τ := fun t : ℝ => max (T/2) (min t T)
  have hτ : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  have hτ' : ∀ t, τ t ∈ Icc (T/2) T := fun t =>
    ⟨le_max_left _ _,max_le (half_lt_self hT).le (min_le_right _ _)⟩
  have hτeq (t : ℝ) (ht : t ∈ Icc (T/2) T) : τ t = t := by
    unfold τ
    rw [min_eq_left ht.2,max_eq_right ht.1]
  have hmem := right_mem_Icc.mpr (half_lt_self hT).le
  let I := fun t => ContinuousMap.const K (w (τ t))
  have hi : Continuous I :=
    ContinuousMap.continuous_const'.comp (hw.comp_continuous hτ hτ')
  have hI : I T = ContinuousMap.const K (w T) := by unfold I; rw [hτeq T hmem]
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp
    (L.continuous.continuousAt (x := 0)) ε hε
  let V := ContinuousLinearMap.compLeftContinuous ℝ K (ForcedSpace.direction (max 2 r)) W
  obtain ⟨a,b,ha,hab,hbT,hshort,Y,U,hY,hfree,herr⟩ :=
    TerminalSmoothing.pulse_and_gap (G := G) hν hT hf I hi V
      (fun t => hrel (w (τ t))) δ hδ
  have haT := hab.trans hbT
  have ham : a ∈ Icc (T/2) T := ⟨by linarith,haT.le⟩
  have hr (p : K) : Reach G ν f 0 T x (realization (max 2 r) (U p).val) := by
    have hp : Reach G ν f 0 a x (u a) := by
      apply Reach.of_free (u := u)
      · simpa only [sub_zero,zero_add] using solution_restrict hu haT.le
      · rw [sub_zero]
    have he : realization (max 2 r) ((I a) p).val = u a := by
      change realization (max 2 r) (w (τ a)).val = _
      rw [hτeq a ham,hwe a ham]
    rw [← he] at hp
    obtain ⟨v,hv,he'⟩ := hfree p
    exact Reach.append ha haT.le hp
      (Reach.append hab.le hbT.le (hY.2 p) (Reach.of_free hv he'))
  have hm (p : K) : L (U p) - L (w T) ∈ variations r := by
    obtain ⟨c,_,v,hv,hend⟩ := (hr p).at_zero
    have he : forget r (L (U p)) = v T := (forget_phase _ _).trans hend.symm
    apply terminal_difference hg hT hf hu ((forget_phase _ _).trans (hwe T hmem))
    · rw [he]
      exact hv.solenoidal T (right_mem_Icc.mpr hT.le)
    · rw [he]
      exact ForcedMean.balance hg hf hv (right_mem_Icc.mpr hT.le)
  let Z : C(K,variations r) := ⟨fun p => ⟨L (U p) - L (w T), hm p⟩,
    ((L.continuous.comp U.continuous).sub continuous_const).subtype_mk _⟩
  refine ⟨Z,fun p => ⟨U p,hr p,add_sub_cancel _ _⟩,?_⟩
  intro p
  rw [hI] at herr
  have hp : dist (U p - (w T + ForcedSpace.direction (max 2 r) (W p))) 0 < δ := by
    rw [dist_zero_right,← dist_eq_norm]
    exact (ContinuousMap.dist_lt_iff hδ).mp herr p
  have he := hclose hp
  rw [L.map_zero,dist_zero_right,L.map_sub,L.map_add] at he
  rw [← Submodule.norm_coe]
  change ‖L (U p) - L (w T) - L (ForcedSpace.direction (max 2 r) (W p))‖ < ε
  rwa [sub_sub]

private theorem match_compact {S X E : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : S →L[ℝ] X) (hi : DenseRange i)
    (P : X →L[ℝ] E) (A : Set X) (x : X) (ε : ℝ) (hε : 0 < ε)
    (hf : ∀ (L : Type) [TopologicalSpace L] [CompactSpace L] [T2Space L],
      ∀ W : C(L,S), ∀ η > 0, ∃ Z : C(L,X), (∀ p, Z p ∈ A) ∧ (∀ p, ‖Z p - i (W p)‖ < η)) :
    ∃ y ∈ A, ‖y - x‖ < ε ∧ P y = P x :=
  Projection.approximate_and_match i hi P A (fun _ _ => hf _) x ε hε

/-- Exact matching of arbitrary finite-dimensional observations together
with approximation in the requested physical Sobolev norm. -/
theorem approximate_and_match (hg : Profiles ω G) (hν : 0 < ν) (hT : 0 < T)
    (hf : PrescribedForce r T f)
    (hrel : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ∀ (b : phase (max 2 r)) (W : C(K,strong (max 2 r))),
      (evolution K G (max 2 r) ν T f (free_endpoint hν hf)).Relates
        (ContinuousMap.const K b) (ContinuousMap.const K b +
          ContinuousLinearMap.compLeftContinuous ℝ K (ForcedSpace.direction (max 2 r)) W))
    (hx : Velocity x) (ht : Velocity target) (hr : MemHs r target)
    (hmean : mean target = mean x + (∫ s in (0:ℝ)..T, mean (f s)))
    {ε : ℝ} (hε : 0 < ε) (E : Submodule ℝ L2) (hE : FiniteDimensional ℝ E) :
    ∃ c : Fin 2 → ℝ → ℝ, Admissible T c ∧ ∃ u,
      Solution ν T x (totalForce f G c) u ∧ Terminal r ε E (u T) target := by
  let _ := hE
  obtain ⟨u,hu,⟨d⟩⟩ := DelayedBounds.construct hν hT hf hx
  have hhalf : T/2 ∈ Ioc (0:ℝ) T := ⟨half_pos hT,(half_lt_self hT).le⟩
  obtain ⟨w,hw,hwe⟩ := d.continuous_phase hν (EnergyApproximation.memLp_data hf.1)
    (le_max_left _ _) hhalf
  obtain ⟨z,rfl⟩ := (SobolevNorm.memHs_iff r _).mp hr
  let L := observePhase (le_max_right 2 r)
  have hb : forget r (L (w T)) = u T := (forget_phase _ _).trans (hwe T (right_mem_Icc.mpr hhalf.2))
  have hz : z - L (w T) ∈ variations r := terminal_difference hg hT hf hu hb ht hmean
  let d₀ : variations r := ⟨z - L (w T),hz⟩
  let A : Set (variations r) := {v | ∃ y : phase (max 2 r),
    Reach G ν f 0 T x (realization (max 2 r) y.val) ∧ L (w T) + (v : H r) = L y}
  let j := TerminalPolynomials.embed (le_max_right 2 r)
  have hfamily : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ∀ W : C(K,TerminalPolynomials.space (max 2 r)), ∀ η : ℝ, 0 < η →
        ∃ Z : C(K,variations r), (∀ p, Z p ∈ A) ∧ (∀ p, ‖Z p - j (W p)‖ < η) := by
    intro K _ _ _ W η hη
    let V : C(K,strong (max 2 r)) := ⟨fun p => (W p).val,continuous_subtype_val.comp W.continuous⟩
    exact last_family hg hν hT hf hu w hw hwe V
      (fun b => TerminalSmoothing.energyShift_of_relates (hrel K b V)) η hη
  obtain ⟨v,⟨y,hy,hv⟩,he,hP⟩ :=
    match_compact j (TerminalPolynomials.dense_embed _)
      (restricted E r) A d₀ (ε / period) (div_pos hε period_pos) hfamily
  obtain ⟨c,hc,U,hU,hend⟩ := hy.at_zero
  refine ⟨c,hc,U,hU,?_⟩
  rw [hend,← forget_phase (le_max_right 2 r)]
  have hv' : L y - z = (v : H r) - (d₀ : H r) := by
    rw [← hv]
    change L (w T) + (v : H r) - z = (v : H r) - (z - L (w T))
    abel
  apply terminal_of_close E (u := z) (v := L y)
  · rw [hv']
    exact he
  · rw [← sub_eq_zero,← map_sub,hv',map_sub,sub_eq_zero]
    exact hP

end ControlFoundations.ForcedTerminal
