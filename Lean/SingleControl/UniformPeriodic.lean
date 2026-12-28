module
public import SingleControl.UniformPeriodicPhase

/-! # Reversal on the torus in physical variables

The radius and the coefficient family are chosen before the viscosity,
incoming velocity and external force. Kinetic errors are measured in
the ordinary volume norm on the torus of side 2π.
-/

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
open Energy.Torus (Graph Stable Path Admissible)
open PhysicalSobolevLowering (lowerNat lowerNat_realize)
variable {m : ℕ} {k : Energy.Forcing} {v w₁ : Sobolev (m : ℝ)}
open Planar.TorusCriterion (spanFamily)
open ControlFoundations.PhysicalObservations (representativeField toL2_representativeField)
open Planar.FiniteControls (total)
variable {G : ι → SmoothField}

theorem physical_error (α : ℝ) (x y z : X) (h : dist y (x + α • z) < ε / period^2) :
    ordinaryL2Norm (view y - (view x + α • view z)) < ε := by
  have he : view (x + α • z) = view x + α • view z := by rw [map_add,map_smul]
  rw [ordinaryL2Norm,← he,← dist_eq_norm,dist_view,← mul_assoc,← sq]
  exact (lt_div_iff₀' (sq_pos_of_pos period_pos)).mp h

theorem periodic_translations (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ)
    (hG : ∀ i, G i ∈ solenoidalFields)
    (hz : v ∈ Energy.Torus.space m k (spanFamily G))
    {D : Set L2} (hd : IsCompact D) (hv : ∀ x ∈ D, Velocity x)
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ →
      ∃ u : ℝ → ι → ℝ → ℝ, Commands a b u ∧
      ∀ α : ℝ, |α| ≤ M → ∀ ν ∈ Icc l L, ∀ F : ℝ → L2,
        Input T F → period^2 * cost T F ≤ R^2 →
        ∀ x ∈ D, ∃ U, Solution ν (b-a) x
          (fun t => total F (fun i => representativeField (G i)) (u α) (a+t)) U ∧
          ordinaryL2Norm (U (b-a) - (x + α • realization m v)) < ε' := by
  obtain ⟨K,hK,hmem⟩ := compact_view hd hv
  obtain ⟨z,hz',ha⟩ := generated hl hle hT R hG hz
  obtain ⟨δ,hδ,h⟩ := ha K hK M _ hM (div_pos (half_pos hε) (sq_pos_of_pos period_pos))
  refine ⟨ε/2,half_pos hε,half_lt_self hε,δ,hδ,fun a b hab ht => ?_⟩
  obtain ⟨f,⟨u,hu,hf⟩,he⟩ := h a b hab ht
  refine ⟨u,hu,?_⟩
  intro α hα ν hν F hF hc x hx
  let q : Parameters l L R T := ⟨ν,hν,F,hF,hc⟩
  obtain ⟨w,hw,rfl⟩ := hmem x hx
  obtain ⟨U,hU,eU⟩ := hf α q w
  rw [physical_drive hG] at hU
  refine ⟨U,hU,?_⟩
  rw [eU,← hz']
  exact physical_error α w (f α q w) z (he α hα q w hw)

end SingleControl.UniformPeriodic
