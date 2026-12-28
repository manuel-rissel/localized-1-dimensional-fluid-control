module
public import SingleControl.UniformPeriodicTranslate

/-! # Reversal for the closed energy graph, including rough inserted directions -/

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

open Energy.Torus (Graph)
open Planar.TorusCriterion (restrict_linear)

theorem approximate_graph (hs : s ∈ Icc 0 S) (hg : (x.val,y.val) ∈ Graph 0 Y s S)
    (hη : 0 < η) :
    ∃ Z, Homogeneous (S-s) (fun t => Y (s+t)) Z ∧
      dist x (read (Z 0)) ≤ η ∧ dist (read (Z (S-s))) y ≤ η := by
  obtain ⟨_,⟨W,hw,_,_,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hg η hη
  rw [Prod.dist_eq] at hd
  obtain ⟨hi,he⟩ := max_lt_iff.mp hd
  refine ⟨_,restrict_linear hw,?_,?_⟩
  · rw [add_zero,read_state (hw.sol _ (left_mem_Icc.mpr hs.2))]
    exact hi.le
  rw [add_sub_cancel,read_state (hw.sol _ (right_mem_Icc.mpr hs.2)),dist_comm]
  exact he.le

theorem Arc.reversal (h : Arc (clock hl hle hT R W) A S N Y)
    (hS : 0 < S) (hs : s ∈ Icc 0 S)
    (h₀ : read (Y 0) ∈ space (clock hl hle hT R W))
    (h₁ : read (Y S) ∈ space (clock hl hle hT R W))
    (hg : (x.val,y.val) ∈ Graph 0 Y s S)
    (hu : x ∈ space (clock hl hle hT R W)) :
    y ∈ space (clock hl hle hT R W) := by
  intro a b hab K hK M hM f hf Q ε hε
  have hn := (norm_nonneg _).trans (h.high _ (left_mem_Icc.mpr hS.le))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    Q.continuous.continuousOn
  have hQ (α : ℝ) (hα : |α| ≤ M) : |Q α| ≤ D :=
    (Real.norm_eq_abs _).ge.trans (hD _ (abs_le.mp hα))
  have hD' := (abs_nonneg _).trans (hQ 0 (by simpa using hM.le))
  obtain ⟨η,hη,he⟩ := choose_tolerance S N D hε
  obtain ⟨Z,hz,hx,hy⟩ := approximate_graph hs hg hη
  exact h.translate hD' hQ hS hs hn h₀ h₁ hu hη he hz hx hy hab hf hK hM

theorem reversal (h : Driven A S Y) (hS : 0 < S) (hs : s ∈ Icc 0 S)
    (h₀ : read (Y 0) ∈ space (clock hl hle hT R W))
    (h₁ : read (Y S) ∈ space (clock hl hle hT R W))
    (hf : ∀ t ∈ Icc 0 S, read (field A t) ∈ space (clock hl hle hT R W))
    (hg : (x.val,y.val) ∈ Graph 0 Y s S)
    (hu : x ∈ space (clock hl hle hT R W)) :
    y ∈ space (clock hl hle hT R W) := by
  obtain ⟨N,hn⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.background.cont 3)
  exact (Arc.mk h hn hf).reversal hS hs h₀ h₁ hg hu

end SingleControl.UniformPeriodic
