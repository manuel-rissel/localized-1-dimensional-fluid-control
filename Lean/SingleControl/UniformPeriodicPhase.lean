module
public import SingleControl.UniformPeriodicGenerated

/-! # The manuscript's mean-zero space of available increments -/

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

open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open PhysicalMean (physicalMean)

/-- At order zero this is A₀. At order one this is its pullback to H₁. -/
def available (P : Clock X (Parameters l L R T) T) (m : ℕ) : Submodule ℝ (Sobolev (m:ℝ)) :=
  (strong m).topologicalClosure ⊓ ambient P m

theorem mem_available : v ∈ available P m ↔
    v ∈ (strong m).topologicalClosure ∧ ∃ x : X,
      view x = realization m v ∧ Available P x := by
  change (_ ∧ v ∈ ambient P m) ↔ _
  rw [mem_ambient]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨x,hx,he⟩
    refine ⟨x,?_,mem_space.mp hx⟩
    change realization 0 x.val = _
    rw [he,view_forget]
  rintro ⟨x,he,hx⟩
  refine ⟨x,mem_space.mpr hx,?_⟩
  have h : realization 0 x.val = realization 0 (forget m v) := he.trans (view_forget _ _).symm
  have hd := norm_realization (x.val - forget m v)
  rw [map_sub,h,sub_self,norm_zero] at hd
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left period_pos.ne'))

theorem available_closed (P : Clock X (Parameters l L R T) T) (m : ℕ) :
    IsClosed (available P m : Set (Sobolev (m:ℝ))) :=
  (strong m).isClosed_topologicalClosure.inter (ambient_closed P m)

theorem return_property (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ)
    (W : ι → X) (m : ℕ) (k : Energy.Forcing) :
    Stable m k (available (clock hl hle hT R W) m) := by
  intro S hS Y F hy h₀ h₁ hf s hs x y hg hx
  refine ⟨?_,stable hl hle hT R W m k S hS Y F hy h₀.2 h₁.2
    (fun t ht => (hf t ht).2) s hs x y hg hx.2⟩
  refine closure_minimal (t := Prod.snd ⁻¹' closure (strong m : Set (Sobolev (m:ℝ))))
    ?_ (isClosed_closure.preimage continuous_snd) hg
  rintro _ ⟨Z,hz,_,he,rfl⟩
  exact subset_closure ((mem_strong_iff m _).mpr
    ⟨Z S,hz.sol S (right_mem_Icc.mpr hs.2),he,rfl⟩)

theorem all_four (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ)
    (hG : ∀ i, G i ∈ solenoidalFields) (h₀ : ∀ i, physicalMean (G i) = 0)
    (m : ℕ) (k : Energy.Forcing) :
    Energy.Torus.space m k (spanFamily G) ≤
      available (clock hl hle hT R (fun i => read (G i))) m := by
  refine le_inf (Energy.Torus.le_phase ?_) (generated_le hl hle hT R hG m k)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (mem_strong_iff m _).mpr ⟨G i,hG i,h₀ i,rfl⟩

end SingleControl.UniformPeriodic
