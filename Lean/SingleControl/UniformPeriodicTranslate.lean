module
public import SingleControl.UniformPeriodicInsert

/-! # Admit a rapid pair only after choosing the incoming and inserted approximation nets -/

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

theorem shorten (hab : Window T a b) (hT : 0 < S) (hf : f ∈ P.reach a b)
    (hK : IsCompact K) (hM : 0 < M) (hη : 0 < η) :
    ∃ D : Set X, IsCompact D ∧ ∀ τ : ℝ, 0 < τ →
      ∃ r ∈ Ioo a b, ∃ δ : ℝ, 0 < δ ∧ δ < τ ∧ b-r = δ*(2*S) ∧
        ∃ g, Covered P a r K M g ∧
          ∀ α : ℝ, |α| ≤ M → ∀ q, ∀ x ∈ K, g α q x ∈ D ∧ dist (g α q x) (f α q x) < η := by
  obtain ⟨D,hD,h⟩ := P.earlier hab hf K hK M hM
  obtain ⟨d,hd,hw⟩ := P.short D hD η hη
  refine ⟨D,hD,fun τ hτ => ?_⟩
  obtain ⟨r,hr,hh,g,hg,hg'⟩ := h (min (τ*(2*S)) d) (by positivity)
  obtain ⟨hτ',hd'⟩ := lt_min_iff.mp hh
  have hr' := sub_pos.mpr hr.2
  refine ⟨r,hr,(b-r)/(2*S),by positivity,(div_lt_iff₀ (by positivity)).mpr hτ',
    (div_mul_cancel₀ _ (by positivity)).symm,g,covered_of_mem hg,?_⟩
  intro α hα q x hx
  obtain ⟨hm,he⟩ := hg' α hα q x hx
  rw [he,dist_comm]
  exact ⟨hm,hw r b ⟨hab.1.trans hr.1.le,hr.2,hab.2.2⟩ hd' q _ hm⟩

theorem Arc.translate (h : Arc (clock hl hle hT R W) A S N Y)
    {D : ℝ} {Q : C(ℝ,ℝ)} (hD : 0 ≤ D) (hQ : ∀ α, |α| ≤ M → |Q α| ≤ D)
    (hS : 0 < S) (hs : s ∈ Icc 0 S) (hN : 0 ≤ N)
    (h₀ : read (Y 0) ∈ space (clock hl hle hT R W))
    (h₁ : read (Y S) ∈ space (clock hl hle hT R W))
    (hu : x ∈ space (clock hl hle hT R W))
    (hη : 0 < η) (he : tolerance S N D η < ε)
    (hz : Homogeneous (S-s) (fun t => Y (s+t)) Z)
    (hx : dist x (read (Z 0)) ≤ η) (hy : dist (read (Z (S-s))) y ≤ η)
    (hab : Window T a b) (hf : f ∈ (clock hl hle hT R W).reach a b)
    (hK : IsCompact K) (hM : 0 < M) :
    ∃ k ∈ (clock hl hle hT R W).reach a b, Near K M ε k (inject Q f y) := by
  obtain ⟨E,hE,hcut⟩ := shorten hab hS hf hK hM hη
  obtain ⟨J,hJ,hj⟩ := homogeneous_bound hz (sub_nonneg.mpr hs.2)
  obtain ⟨C,hC,V,hv⟩ := prepare (hl.le.trans hle) h.driven.reverse hS hE hη
  obtain ⟨τ,hτ,ht⟩ := small_scale (C+D*J) (loss L (C+D*J)) S R hη
  obtain ⟨r,hr,δ,hδ,hδ',heq,g,hg,hg'⟩ := hcut τ hτ
  have hc : Scale S N (C+D*J) (loss L (C+D*J)) R η δ :=
    ⟨hδ,hS,hN,by positivity,(ht δ hδ hδ').1,(ht δ hδ hδ').2⟩
  have hv' := hv.lift (f := g) hl (fun α hα q x hx => (hg' α hα q x hx).1)
  have ha : Window T a r := ⟨hab.1,hr.1,hr.2.le.trans hab.2.2⟩
  obtain ⟨k,hk,hk'⟩ := h.insert hv' hK hM hD hQ hs h₀ h₁ hz hu hx hy hJ hj hc
    ha hab.2.2 heq hg (fun α hα q x hx => hv.initial _ _ (hg' α hα q x hx).1)
  obtain ⟨m,hm,hm'⟩ := hk _ (sub_pos.mpr he)
  refine ⟨m,hm,?_⟩
  intro α hα q p hp
  apply (dist_triangle _ (k α q p) _).trans_lt
  apply lt_of_lt_of_le (add_lt_add_of_lt_of_le (hm' α hα q p hp)
    ((dist_triangle _ (g α q p + Q α • y) _).trans (add_le_add (hk' α hα q p hp)
      (show dist (g α q p + Q α • y) (inject Q f y α q p) ≤ η by
        rw [inject,dist_add_right]
        exact (hg' α hα q p hp).2.le))))
  unfold tolerance
  linarith

end SingleControl.UniformPeriodic
