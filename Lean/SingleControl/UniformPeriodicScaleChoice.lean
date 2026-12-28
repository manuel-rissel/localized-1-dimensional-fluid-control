module
public import SingleControl.UniformPeriodicTurn

/-! # The rapid-passage stability factor is fixed before the approximation net -/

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

def envelope (S N : ℝ) := Real.exp ((4*embedding*(N+1)+2)*(2*S))

theorem height_nonneg (hδ : 0 < δ) (hn : 0 ≤ N) (hc : 0 ≤ C) :
    0 ≤ height δ N C := by unfold height; positivity

theorem exponent_bound (hδ : 0 < δ) (hS : 0 < S) (hn : 0 ≤ N) (hc : 0 ≤ C)
    (hs : δ*(C+1) ≤ 1) (hd : d ≤ δ*(2*S)) :
    Real.exp (rate (height δ N C + 1) δ * d) ≤ envelope S N := by
  have hδ1 : δ ≤ 1 := (le_mul_of_one_le_right hδ.le (le_add_of_nonneg_left hc)).trans hs
  have hh : (height δ N C + 1) * δ ≤ N+1 := by
    rw [height,add_mul,one_mul,div_mul_cancel₀ _ hδ.ne']
    linarith only [hs]
  have he : rate (height δ N C+1) δ * δ ≤ 4*embedding*(N+1)+2 := by
    rw [rate,add_mul,inv_mul_cancel₀ hδ.ne',add_mul,one_mul,← mul_assoc 4,
      mul_assoc (4*embedding)]
    linarith only [hδ1,mul_le_mul_of_nonneg_left hh (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 4) embedding_nonneg)]
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left hd
    (rate_nonneg (add_nonneg (height_nonneg hδ hn hc) zero_le_one) hδ)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem small_scale (C B S R : ℝ) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ →
      δ*(C+1) ≤ 1 ∧ 2*δ*((δ*(2*S))*(B+1)^2 + (R/period)^2/period^2) ≤ η^2 := by
  let F := fun u : ℝ => 2*u*((u*(2*S))*(B+1)^2 + (R/period)^2/period^2)
  have hf : Continuous F := by unfold F; fun_prop
  have he : ∀ᶠ u : ℝ in 𝓝 0, u*(C+1) < 1 ∧ F u < η^2 := by
    have h₁ : Continuous (fun u : ℝ => u * (C+1)) := by fun_prop
    have h₂ : F 0 < η^2 := by simpa [F] using sq_pos_of_pos hη
    exact (h₁.continuousAt.eventually (gt_mem_nhds (by simp : (0:ℝ)*(C+1) < 1))).and
      (hf.continuousAt.eventually (gt_mem_nhds h₂))
  obtain ⟨τ,hτ,hh⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨τ,hτ,fun δ hδ hd => ?_⟩
  obtain ⟨h₁,h₂⟩ := hh (show δ ∈ Metric.ball (0:ℝ) τ by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ])
  exact ⟨h₁.le,h₂.le⟩

theorem charge_small (hδ : 0 < δ) (hw : Window T a b) (hd : b-a ≤ δ*(2*S))
    (h : 2*δ*((δ*(2*S))*(B+1)^2 + (R/period)^2/period^2) ≤ η^2)
    (q : Parameters l L R T) : charge δ (B+1) a b q ≤ η^2 := by
  apply (charge_bound hδ (B+1) hw q).trans
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) le_rfl)
    (mul_nonneg zero_le_two hδ.le)).trans h

end SingleControl.UniformPeriodic
