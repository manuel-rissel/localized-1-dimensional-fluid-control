module
public import SingleControl.UniformPeriodicScaleChoice

/-! # Propagating a common incoming tolerance through a rapid passage -/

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

variable {ρ D : ℝ}

def radius (S N η ρ : ℝ) := Real.sqrt (envelope S N * (ρ^2 + η^2))

def tolerance (S N D η : ℝ) :=
  radius S N η (radius S N η η + D*η) + (η + D*η) + η

theorem choose_tolerance (S N D : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ tolerance S N D η < ε := by
  have hc : Continuous (tolerance S N D) := by
    unfold tolerance radius
    fun_prop
  have hs : tolerance S N D 0 < ε := by simpa [tolerance,radius] using hε
  exact (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (hc.continuousAt.eventually (gt_mem_nhds hs)) :
      ∀ᶠ η : ℝ in 𝓝[>] 0, tolerance S N D η < ε)).exists

structure Scale (S N C B R η δ : ℝ) : Prop where
  pos : 0 < δ
  time : 0 < S
  high : 0 ≤ N
  bound : 0 ≤ C
  small : δ*(C+1) ≤ 1
  budget : 2*δ*((δ*(2*S))*(B+1)^2 + (R/period)^2/period^2) ≤ η^2

theorem Passage.apply_bound (h : Passage P K M δ (height δ N C) B s t f g)
    (hsc : Scale S N C B R η δ) (hs : 0 ≤ s) (ht : s ≤ t) (ht' : t ≤ T)
    (hd : t-s ≤ δ*(2*S))
    (ha : Window T a s) (hj : Covered P a s K M j)
    (he : ∀ α : ℝ, |α| ≤ M → ∀ q, ∀ x ∈ K, dist (j α q x) (f α q x) ≤ ρ) :
    ∃ v, Covered P a t K M v ∧ ∀ α : ℝ, |α| ≤ M → ∀ q, ∀ x ∈ K,
      dist (v α q x) (g α q x) ≤ radius S N η ρ := by
  obtain ⟨v,hv,hw⟩ := h a ha j hj
  have hex := exponent_bound hsc.pos hsc.time hsc.high hsc.bound hsc.small hd
  refine ⟨v,hv,fun α hα q x hx => Real.le_sqrt_of_sq_le ((hw α hα q x hx).trans ?_)⟩
  have hc : charge δ (B+1) s t q ≤ η^2 := by
    rcases ht.eq_or_lt with rfl|hlt
    · rw [charge_zero,Pi.zero_apply]
      exact sq_nonneg _
    exact charge_small hsc.pos ⟨hs,hlt,ht'⟩ hd hsc.budget q
  exact mul_le_mul hex
    (add_le_add (pow_le_pow_left₀ dist_nonneg (he α hα q x hx) 2) hc)
    (add_nonneg (sq_nonneg _) (charge_nonneg hsc.pos _ ht q)) (Real.exp_pos _).le

theorem dist_inject {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y p q : E} {c : ℝ} (hc : |c| ≤ D) (hp : dist p q ≤ η) (hx : dist x y ≤ ρ) :
    dist (x + c • p) (y + c • q) ≤ ρ + D*η := by
  apply (dist_add_add_le _ _ _ _).trans
  refine add_le_add hx ?_
  rw [dist_smul₀,Real.norm_eq_abs]
  exact mul_le_mul hc hp dist_nonneg ((abs_nonneg _).trans hc)

end SingleControl.UniformPeriodic
