module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Delay

/-! # Terminal approximation from a single order-one return space -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open ControlFoundations.Registry
open PhysicalPhaseSpace (smoothStates mem_smoothStates_iff)
open PhysicalObservations (realization realization_realize)
open ForcedEvolution (phase solution_restrict)
open ForcedSpace (direction)
open TerminalSmoothing
open FiniteControls
open PhysicalSobolevLowering (lowerNat lowerNat_realize)

variable {m r : ℕ} {ν T b : ℝ} {f : ℝ → L2} {K : Type} [TopologicalSpace K] [CompactSpace K]
variable {ι : Type} [Fintype ι] {G : ι → C(Torus, Registry.Plane)} {x : L2} {u : ℝ → L2}

/-- Use the order-one jump at a fixed time before the endpoint.
The final smoothing interval is fixed first, so the incoming energy
error can be chosen after that interval has been fixed. -/
theorem last_approx (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T f)
    (hu : Solution ν T x f u) (w : ℝ → phase (max 2 r)) (hw : ContinuousOn w (Icc (T/2) T))
    (hwe : ∀ t ∈ Icc (T/2) T, realization (max 2 r) (w t).val = u t)
    (w₁ : ℝ → phase 1) (hw₁ : ContinuousOn w₁ (Icc (T/2) T))
    (hwe₁ : ∀ t ∈ Icc (T/2) T, realization 1 (w₁ t).val = u t)
    {he : ForcedReach.FreeEndpoint 1 ν T f} (hj : LastJump G 1 ν T f he) :
    LastApprox G ν T f x (w T) := by
  intro K' _ _ _ D ε hε
  let m := max 2 r
  have hm : 1 ≤ m := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  let W := ContinuousLinearMap.compLeftContinuous ℝ K' (direction m) D
  let D' := ContinuousLinearMap.compLeftContinuous ℝ K' (lowerStrong hm) D
  let W' := ContinuousLinearMap.compLeftContinuous ℝ K' (direction 1) D'
  let τ := fun t : ℝ => max (T/2) (min t T)
  have hτ : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  have hτ' : ∀ t, τ t ∈ Icc (T/2) T := fun t =>
    ⟨le_max_left _ _,max_le (half_lt_self hT).le (min_le_right _ _)⟩
  have hτeq (t : ℝ) (ht : t ∈ Icc (T/2) T) : τ t = t := by
    unfold τ
    rw [min_eq_left ht.2,max_eq_right ht.1]
  let I := fun t => ContinuousMap.const K' (w (τ t))
  let J := fun t => ContinuousMap.const K' (w₁ (τ t))
  have hi : Continuous I :=
    ContinuousMap.continuous_const'.comp (hw.comp_continuous hτ hτ')
  have hi' : Continuous J :=
    ContinuousMap.continuous_const'.comp (hw₁.comp_continuous hτ hτ')
  obtain ⟨d,hd,hgap⟩ := short_gap hν hf (I T + W) _ (half_pos hε)
  obtain ⟨s,hs,hcont⟩ := Metric.continuousAt_iff.mp
    ((hi.add (continuous_const (y := W))).continuousAt (x := T)) d hd
  have ht : 0 < T/4 := by positivity
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min ht (lt_min hd hs))
  obtain ⟨hlT,hld,hls⟩ : l < T/4 ∧ l < d ∧ l < s := by simpa only [lt_min_iff] using hl'
  let b := T-l
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hbT : b < T := sub_lt_self T hl
  have hX : dist (I b + W) (I T + W) < d := hcont (by
    simpa only [b,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hl] using hls)
  obtain ⟨Y,hY,herr⟩ := hgap b hb hbT (by dsimp [b]; linarith) (I b + W) hX
  obtain ⟨ρ,hρ,hsmooth⟩ := fixed_mixed_gap he hν hf hb hbT hY _ (half_pos hε)
  have hrel : EnergyShift (evolution K' G 1 ν T f he) (J b) (J b + W') :=
    energyShift_of_relates (hj K' _ D')
  obtain ⟨d',hd',hpulse⟩ := hrel ρ hρ
  obtain ⟨s',hs',hcont'⟩ := Metric.continuousAt_iff.mp (hi'.continuousAt (x := b)) d' hd'
  obtain ⟨h,hh,hh'⟩ := exists_between (lt_min ht (lt_min hd' hs'))
  obtain ⟨hhT,hhd,hhs⟩ : h < T/4 ∧ h < d' ∧ h < s' := by simpa only [lt_min_iff] using hh'
  let a := b-h
  have hab : a < b := sub_lt_self b hh
  have ham : a ∈ Icc (T/2) T := ⟨by dsimp [a,b]; linarith,(hab.trans hbT).le⟩
  have ha : 0 ≤ a := (half_pos hT).le.trans ham.1
  have hJ : dist (J a) (J b) < d' := hcont' (by
    simpa only [a,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hh] using hhs)
  obtain ⟨U,hU,hclose⟩ := hpulse a b ha hbT.le hab (by dsimp [a]; linarith) (J a) hJ
  obtain ⟨Z,hZ,hfinal⟩ := hsmooth U (by
    intro p
    have heq : realization 1 ((J b + W') p).val = realization m ((I b + W) p).val := by
      change realization 1 ((w₁ (τ b)).val + (lowerStrong hm (D p)).val) =
        realization m ((w (τ b)).val + (D p).val)
      rw [map_add,map_add,lower_strong_realization,hwe _ (hτ' _),hwe₁ _ (hτ' _)]
    rw [← heq]
    exact hclose p)
  refine ⟨Z,?_,?_⟩
  · intro p
    have hp : Reach G ν f 0 a x (u a) := by
      apply Reach.of_free (u := u)
      · simpa only [sub_zero,zero_add] using solution_restrict hu ham.2
      · rw [sub_zero]
    have hie : realization 1 ((J a) p).val = u a := by
      change realization 1 (w₁ (τ a)).val = _
      rw [hτeq a ham,hwe₁ a ham]
    rw [← hie] at hp
    obtain ⟨v,hv,hv'⟩ := hZ p
    exact Reach.append ha ham.2 hp
      (Reach.append hab.le hbT.le (hU.2 p) (Reach.of_free hv hv'))
  · have hdist : dist Z (I T + W) < ε :=
      (dist_triangle Z Y _).trans_lt ((add_lt_add hfinal herr).trans_eq (add_halves ε))
    have heq : I T = ContinuousMap.const K' (w T) := by
      unfold I
      rw [hτeq T (right_mem_Icc.mpr (half_lt_self hT).le)]
    rw [heq] at hdist
    exact (ContinuousMap.dist_lt_iff hε).mp hdist

end Planar.TorusCriterion
