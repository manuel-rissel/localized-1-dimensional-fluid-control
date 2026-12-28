module
public import SingleControl.UniformPeriodicErrors

/-! # Reversal and insertion, with two independent smooth approximation errors -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T R B M t d a b c l L : ℝ} {x y z : X} {F G : ℝ → L2}
open PhysicalEnergyEvolution (norm_sq_hasDerivAt abs_real_inner_le_norm)
open PhysicalControlReachability (rhs)
open PhysicalForcedReference (Reference field)
open PhysicalTrajectoryUniqueness (derivativeBound_le_H3)
open EnergyApproximation (velocity memLp_family)
variable {δ H : ℝ} {p q w : SmoothField} {Y Z : ℝ → SmoothField}
variable {hl : 0 < l} {hle : l ≤ L} {hT : 0 < T} {s r : ℝ}
  {K : Set X} {ε η : ℝ}
variable {ι : Type} [Fintype ι] {W : ι → X}
open Energy.Torus (Driven)
open ControlFoundations.ScalarForcing.Coast (Affine Homogeneous ansatz time_mem)
open PhysicalPulseBounds (residualConstant)
variable {A : CanonicalLinearizedProjection.Family} {V : ℝ → SmoothField}
  {S N C : ℝ}
variable {P : Clock X (Parameters l L R T) T} {f g j : Family l L R T}
variable {U : Paths l L R T}

variable {D J : ℝ} {Q : C(ℝ,ℝ)}

theorem pair_passages (h₁ : Passage P K M δ (height δ N C) B r s f g)
    (h₂ : Passage P K M δ (height δ N C) B s t (inject Q g x) (inject Q f y))
    (hsc : Scale S N C B R η δ) (ha : Window T a r) (hr : r ≤ s)
    (hs : s ≤ t) (ht : t ≤ T) (hd : t-r ≤ δ*(2*S))
    (hK : IsCompact K) (hM : 0 < M) (hQ : ∀ α, |α| ≤ M → |Q α| ≤ D)
    {u v : X} (hu : u ∈ space P) (hx : dist u x ≤ η) (hy : dist y v ≤ η)
    (hj : Covered P a r K M j) (he : Near K M η j f) :
    ∃ k, Covered P a t K M k ∧ ∀ α : ℝ, |α| ≤ M → ∀ q, ∀ p ∈ K,
      dist (k α q p) (j α q p + Q α • v) ≤
      radius S N η (radius S N η η + D*η) + (η + D*η) := by
  have har := ha.1.trans ha.2.1.le
  obtain ⟨k,hk,hk'⟩ := h₁.apply_bound hsc har hr (hs.trans ht)
    ((sub_le_sub_right hs r).trans hd) ha hj (fun α hα q p hp => (he α hα q p hp).le)
  have haw : Window T a s := ⟨ha.1,ha.2.1.trans_le hr,hs.trans ht⟩
  have hi : Covered P a s K M (inject Q k u) := hk.jump haw hK hM hu Q
  obtain ⟨l,hl,hl'⟩ := h₂.apply_bound hsc (har.trans hr) hs ht
    ((sub_le_sub_left hr t).trans hd) haw hi
    (fun α hα q p hp => dist_inject (hQ α hα) hx (hk' α hα q p hp))
  refine ⟨l,hl,fun α hα q p hp => (dist_triangle _ (inject Q f y α q p) _).trans ?_⟩
  exact add_le_add (hl' α hα q p hp) (dist_inject (hQ α hα) hy
    (by rw [dist_comm]; exact (he α hα q p hp).le))

theorem Arc.insert (h : Arc (clock hl hle hT R W) A S N Y)
    (hv : Corrector K M S C (fun t => -Y (S-t)) U)
    (hK : IsCompact K) (hM : 0 < M) (hD : 0 ≤ D) (hQ : ∀ α, |α| ≤ M → |Q α| ≤ D)
    (hs : s ∈ Icc 0 S)
    (h₀ : read (Y 0) ∈ space (clock hl hle hT R W))
    (h₁ : read (Y S) ∈ space (clock hl hle hT R W))
    (hz : Homogeneous (S-s) (fun t => Y (s+t)) Z)
    (hu : x ∈ space (clock hl hle hT R W)) (hx : dist x (read (Z 0)) ≤ η)
    (hy : dist (read (Z (S-s))) y ≤ η)
    (hJ : 0 ≤ J) (hj : ∀ t ∈ Icc 0 (S-s), ‖realize 3 (Z t)‖ ≤ J)
    (hsc : Scale S N (C+D*J) (loss L (C+D*J)) R η δ)
    (ha : Window T a r) (hb : b ≤ T) (hd : b-r = δ*(2*S))
    (hf : Covered (clock hl hle hT R W) a r K M f) (he : Near K M η f (sample U 0)) :
    ∃ k, Covered (clock hl hle hT R W) a b K M k ∧
      ∀ α : ℝ, |α| ≤ M → ∀ q, ∀ p ∈ K,
        dist (k α q p) (f α q p + Q α • y) ≤
        radius S N η (radius S N η η + D*η) + (η + D*η) := by
  let e := r + δ*(S+s)
  have hr := ha.1.trans ha.2.1.le
  have hδ := hsc.pos
  have hh := height_nonneg hδ hsc.high hsc.bound
  have hed : e-r = δ*(S+s) := add_sub_cancel_left _ _
  have hde : b-e = δ*(S-s) := by linear_combination hd - hed
  have hre := sub_nonneg.mp (hed.symm ▸ mul_nonneg hδ.le (add_nonneg hsc.time.le hs.1))
  have heb := sub_nonneg.mp (hde.symm ▸ mul_nonneg hδ.le (sub_nonneg.mpr hs.2))
  have hpre := h.inward (hv.enlarge (le_add_of_nonneg_right (mul_nonneg hD hJ)))
    hK hM hδ hh hsc.time hs h₀ h₁ hr (heb.trans hb) hed
  have hpost := h.outward hv hK hM hδ hD hQ hh hs h₁ hz hj (hr.trans hre) hb hde
  exact pair_passages hpre hpost hsc ha hre heb hb hd.le hK hM hQ hu hx hy hf he

end SingleControl.UniformPeriodic
