module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Flow
public import Planar.Periodic.Jump
public import Planar.Periodic.SmoothTargets

/-!
# Order-one terminal families and prescribed observations

The last jump of the terminal fluctuation argument and the correction of §3.3. The dynamical
hypothesis is availability of smooth increments for compact families at
order one. The continuous free endpoint and the compact family of
reachable variations used in the Brouwer argument are constructed here.

The argument adapts ControlFoundations.ForcedTerminal (Apache-2.0) with a direct
terminal jump in the closed H¹ phase and general Sobolev observations.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase solution_restrict)
open ControlFoundations.ForcedReach (Reach evolution FreeEndpoint)
open ControlFoundations.ForcedTerminal (observePhase forget_phase difference_mem)
open ControlFoundations.PhysicalObservations (realization strong)
open ControlFoundations.SobolevObservations (H forget variations inclusion inclusion_dense)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2} {W : C(Torus, Registry.Plane)}

/-- Smooth zero-mean increments in the closed order-one phase, uniformly
over each compact family of parameters. This is a dynamical hypothesis. -/
def LastJump (W : C(Torus, Registry.Plane)) (ν T : ℝ) (f : ℝ → L2)
    (he : FreeEndpoint 1 ν T f) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
  ∀ b : phase 1, ∀ V : C(K,strong 1),
    (evolution K (fun _ => W) 1 ν T f he).Relates (ContinuousMap.const K b)
      (ContinuousMap.const K b +
        ContinuousLinearMap.compLeftContinuous ℝ K (ForcedSpace.direction 1) V)

private theorem reached_mean (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hW : (∫ q, W q ∂haar) = 0) {y : L2}
    (h : Reach (fun _ => W) ν f 0 T x y) :
    Velocity y ∧ mean y = mean x + (∫ t in (0:ℝ)..T, mean (f t)) := by
  obtain ⟨c,hc,v,hv,hend⟩ := h.at_zero
  rw [ScalarForcing.collapse] at hv
  have hac : Continuous (c 0 + c 1) := ((hc 0).1.add (hc 1).1).continuous
  obtain ⟨hf',hr'⟩ := energy_add_profile hf hr W hac
  have hw : mean (toL2 W) = 0 := by
    funext i
    rw [Momentum.mean_toL2, hW]
    fin_cases i <;> simp [component]
  have hm : ∀ t, mean (f t + (c 0 + c 1) t • toL2 W) = mean (f t) := by
    intro t
    rw [← ForcedMean.meanCLM_apply, map_add, map_smul, ForcedMean.meanCLM_apply,
      ForcedMean.meanCLM_apply, hw, smul_zero, add_zero]
  rw [← hend]
  refine ⟨hv.solenoidal T (right_mem_Icc.mpr hT.le), ?_⟩
  rw [energy_mean hT hx hf' hr' hv]
  simp only [hm]

/-- The order-one jump produces a single continuous family of physically
reachable terminal differences, all with zero mean. -/
theorem last_variations (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hW : (∫ q, W q ∂haar) = 0) (hu : Solution ν T x f u)
    (w : ℝ → phase 1) (hw : ContinuousOn w (Icc (T/2) T))
    (hwe : ∀ t ∈ Icc (T/2) T, realization 1 (w t).val = u t)
    {he : FreeEndpoint 1 ν T f} (hj : LastJump W ν T f he)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (D : C(K,strong 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : C(K,variations 1),
      (∀ p, Reach (fun _ => W) ν f 0 T x
        (forget 1 (observePhase (le_refl 1) (w T) + (Z p : H 1)))) ∧
      ∀ p, ‖Z p - inclusion (le_refl 1) (D p)‖ < ε := by
  let L := observePhase (le_refl 1)
  let e := evolution K (fun _ => W) 1 ν T f he
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp
    (L.continuous.continuousAt (x := 0)) ε hε
  obtain ⟨a,ha,U,hU,herr⟩ := jump_at_endpoint e hT le_rfl w hw _ (hj K (w T) D) δ hδ
  have ha₀ := (half_pos hT).trans ha.1
  have hreach (p : K) : Reach (fun _ => W) ν f 0 T x (realization 1 (U p).val) := by
    have hp : Reach (fun _ => W) ν f 0 a x (u a) := by
      apply Reach.of_free (u := u)
      · simpa only [sub_zero,zero_add] using solution_restrict hu ha.2.le
      · rw [sub_zero]
    rw [← hwe a (Ioo_subset_Icc_self ha)] at hp
    exact Reach.append ha₀.le ha.2.le hp (hU.2 p)
  have hB : forget 1 (L (w T)) = u T :=
    (forget_phase _ _).trans (hwe T (right_mem_Icc.mpr (half_lt_self hT).le))
  have hm (p : K) : L (U p) - L (w T) ∈ variations 1 := by
    obtain ⟨hv,hmean⟩ := reached_mean hT hx hf hr hW (hreach p)
    apply difference_mem
    · rw [show forget 1 (L (U p)) = _ from forget_phase _ _]
      exact hv
    · rw [hB]
      exact hu.solenoidal T (right_mem_Icc.mpr hT.le)
    · rw [hB, energy_mean hT hx hf hr hu, show forget 1 (L (U p)) = _ from forget_phase _ _]
      exact hmean
  let Z : C(K,variations 1) := ⟨fun p => ⟨L (U p) - L (w T), hm p⟩,
    ((L.continuous.comp U.continuous).sub continuous_const).subtype_mk _⟩
  refine ⟨Z,?_,?_⟩
  · intro p
    change Reach _ ν f 0 T x (forget 1 (L (w T) + (L (U p) - L (w T))))
    rw [add_sub_cancel, show forget 1 (L (U p)) = _ from forget_phase _ _]
    exact hreach p
  · intro p
    have hp : dist (U p - (w T + ForcedSpace.direction 1 (D p))) 0 < δ := by
      rw [dist_zero_right,← dist_eq_norm]
      exact herr p
    have hz := hclose hp
    rw [L.map_zero,dist_zero_right,L.map_sub,L.map_add] at hz
    rw [← Submodule.norm_coe]
    change ‖L (U p) - L (w T) - L (ForcedSpace.direction 1 (D p))‖ < ε
    rwa [sub_sub]

/-- The finite-dimensional exact observation follows from availability,
without any additional regularity of the drive or target. -/
theorem hits_of_last_jump (hν : 0 < ν) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hW : (∫ q, W q ∂haar) = 0) {he : FreeEndpoint 1 ν T f} (hj : LastJump W ν T f he)
    (hx : Velocity x) (v : V 1)
    (hm : mean (forget 1 v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)))
    {k : ℕ} (L : V 1 →L[ℝ] (Fin k → ℝ)) : Hits W ν T ε f x v L := by
  obtain ⟨u,hu,⟨d⟩⟩ := order_one_data hν hT hx hf hr
  have ht : T / 2 ∈ Ioc (0:ℝ) T := ⟨half_pos hT, (half_lt_self hT).le⟩
  obtain ⟨w,hw,hwe⟩ := order_one_continuous_phase d hν hf ht
  let B := observePhase (le_refl 1) (w T)
  have hB : forget 1 B = u T := (forget_phase _ _).trans (hwe T (right_mem_Icc.mpr ht.2))
  have hv : Velocity (forget 1 B) := by rw [hB]; exact hu.solenoidal T (right_mem_Icc.mpr hT.le)
  let target : variations 1 := ⟨v.val-B, difference_mem v.property hv
    (by rw [hB,energy_mean hT hx hf hr hu]; exact hm)⟩
  let attainable : Set (variations 1) :=
    {q | Reach (fun _ => W) ν f 0 T x (forget 1 (B + q.val))}
  obtain ⟨A,hA⟩ := extend_observation L
  obtain ⟨q,hq,hd,hp⟩ := match_compact
    (inclusion (le_refl 1)) (inclusion_dense _) (A.domRestrict (variations 1)) attainable
    target (ε/period) (div_pos hε period_pos)
    (fun _ _ _ _ => last_variations hT hx hf hr hW hu w hw hwe hj)
  have hreach : Reach (fun _ => W) ν f 0 T x (forget 1 (B+q.val)) := hq
  obtain ⟨c,hc,U,hU,hfinal⟩ := hreach.at_zero
  rw [ScalarForcing.collapse] at hU
  have hy : Velocity (forget 1 (B+q.val)) := by
    rw [← hfinal]
    exact hU.solenoidal T (right_mem_Icc.mpr hT.le)
  let y : V 1 := ⟨B+q.val,hy⟩
  have hdif : y.val - v.val = q.val - target.val := by
    change B + q.val - v.val = q.val - (v.val - B)
    abel
  refine ⟨c 0 + c 1,(hc 0).1.add (hc 1).1,(hc 0).2.1.add (hc 1).2.1,
    (tsupport_add (c 0) (c 1)).trans (union_subset (hc 0).2.2 (hc 1).2.2),
    U,hU,y,hfinal.symm,?_,?_⟩
  · have hend : U T = forget 1 y.val := hfinal
    rw [hend,← map_sub,SobolevObservations.hsNorm_eq,hdif,mul_comm]
    exact (lt_div_iff₀ period_pos).mp hd
  · rw [← hA y,← hA v,← sub_eq_zero,← map_sub,hdif,map_sub,sub_eq_zero]
    exact hp

/-- A sufficient availability statement remains only for those short
solenoidal drives that have no H¹ terminal interval. -/
theorem target_of_last_jump {ω : Set Torus} (z : ℝ × ℝ) {b : ℝ} (hb : 0 < b)
    (hsmall : 10 * b < 1) (hl : ControlRegionGeometry.localizationSet z b ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω) {ρ : ℝ} (hρ : 0 < ρ)
    (hj : ∀ ν T : ℝ, ∀ hν : 0 < ν, 0 < T → T < ρ →
      ∀ f : ℝ → L2, ∀ hf : MemL2Hs 0 T f,
      ∀ hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t),
      (∀ t, IsWeaklySolenoidal (f t)) → ¬ RegularTail T f →
      (∫ t in (0:ℝ)..T, hsNorm 0 (f t) ^ 2) < ρ →
      LastJump (ScalarForcing.field z hb) ν T f (OrderOne.free_endpoint hν hf hr)) :
    Target ω := by
  have hW := ScalarForcing.profile z hb hsmall hl
  refine ⟨ScalarForcing.field z hb,hW,(short_chart_reduction z hb hsmall hl hρ).mpr ?_⟩
  intro ν T ε hν hT hshort hε k _ f hf hr hsol htail hcost x hx _ s hs hm L
  refine hits_of_last_jump hν hT hε hf hr hW.2.2.2.2.1
    (hj ν T hν hT hshort f hf hr hsol htail hcost) hx (smoothVelocity 1 s hs) ?_ L
  rw [smooth_underlying]
  exact hm

end Planar.Periodic
