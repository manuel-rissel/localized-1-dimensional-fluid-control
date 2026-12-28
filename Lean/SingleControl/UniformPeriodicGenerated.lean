module
public import SingleControl.UniformPeriodicStable

/-! # All generated periodic directions are uniform translations -/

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

omit [Fintype ι] in
private theorem span_decomposed {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (G : ι → E) (f : E →ₗ[ℝ] F)
    (A : Submodule ℝ F) (h : ∀ i, f (G i) ∈ A) :
    Submodule.span ℝ (Set.range G) ≤ A.comap f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

omit [Fintype ι] in
theorem ambient_span (hG : ∀ i, G i ∈ solenoidalFields)
    (h : ∀ i, read (G i) ∈ space P) :
    spanFamily G ≤ (ambient P m).comap (realize m) := by
  exact span_decomposed G (realize m) (ambient P m) (fun i =>
    (ambient_state (P := P) (m := m) (hG i)).mpr (h i))

theorem generated_le (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ)
    (hG : ∀ i, G i ∈ solenoidalFields) (m : ℕ) (k : Energy.Forcing) :
    Energy.Torus.space m k (spanFamily G) ≤
      ambient (clock hl hle hT R (fun i => read (G i))) m := by
  refine Energy.Torus.minimal ⟨ambient_span hG ?_,ambient_closed _ _,stable hl hle hT R _ m k⟩
  intro i
  exact index_mem (W := fun i => read (G i)) i (hG i) (read_state (hG i))

theorem physical_pullback (m : ℕ) (u : Sobolev (m:ℝ)) :
    PeriodL2.pullback period_pos (realization m u) = period • u.val := by
  change PeriodL2.pullback period_pos (PeriodRealSobolev.rescale period_pos _ u).val = _
  rw [← PeriodRealSobolev.coordinate_underlying,PeriodRealSobolev.coordinate_rescale]
  rfl

theorem view_forget (m : ℕ) (u : Sobolev (m:ℝ)) :
    realization 0 (forget m u) = realization m u := by
  apply (PeriodL2.pullback period_pos).injective
  rw [physical_pullback,physical_pullback]
  exact congrArg (period • ·) (PhysicalSobolevLowering.lowerNat_underlying _ _ (Nat.zero_le m) u)

theorem generated (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ)
    (hG : ∀ i, G i ∈ solenoidalFields)
    (hv : v ∈ Energy.Torus.space m k (spanFamily G)) :
    ∃ x : X, view x = realization m v ∧
      Available (clock hl hle hT R (fun i => read (G i))) x := by
  obtain ⟨x,hx,he⟩ := mem_ambient.mp (generated_le hl hle hT R hG m k hv)
  refine ⟨x,?_,mem_space.mp hx⟩
  change realization 0 x.val = _
  rw [he,view_forget]

theorem compact_view {D : Set L2} (hd : IsCompact D) (hv : ∀ x ∈ D, Velocity x) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∈ D, ∃ z ∈ K, view z = x := by
  choose f hf using fun x : ↥D => exists_view (hv x.val x.property)
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply convergence
    simp only [hf]
    exact continuous_subtype_val.continuousAt
  let := isCompact_iff_compactSpace.mp hd
  exact ⟨range f,isCompact_range hc,fun x hx => ⟨_,mem_range_self (f := f) ⟨x,hx⟩,hf _⟩⟩

theorem physical_drive (hG : ∀ i, G i ∈ solenoidalFields) (F : ℝ → L2) (u : ι → ℝ → ℝ) :
    drive F (fun i => read (G i)) u = total F (fun i => representativeField (G i)) u := by
  funext t
  simp only [drive,total,toL2_representativeField,read_state (hG _),view_state]

end SingleControl.UniformPeriodic
