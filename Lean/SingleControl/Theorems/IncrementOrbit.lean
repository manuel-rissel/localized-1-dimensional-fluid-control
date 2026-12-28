module
public import SingleControl.Theorems.IncrementSignals
public import SingleControl.Theorems.IncrementTorus
public import SingleControl.Theorems.IncrementInitial

/-! # Finite velocity jumps for physical periodic solutions -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

open Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (realization representativeField)
open PhysicalPhaseSpace (solenoidalFields)
open RealSmoothSobolev (SmoothField)
open TorusSobolev (Sobolev)
open SingleControl.UniformPeriodic
open Planar.FiniteControls (total)
open Planar.TorusCriterion (spanFamily)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {l L R T ε : ℝ} {ι J : Type} [Fintype ι] [TopologicalSpace J] [CompactSpace J]
  {m : ℕ} {k : Energy.Forcing} {G : ι → SmoothField}

theorem torus_evolution (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ)
    (W : ι → X) : Evolution (clock hl hle hT R W) := by
  constructor
  · intro a s b has hsb q x
    have hab : Window T a b := ⟨has.1,has.2.1.trans hsb.2.1,hsb.2.2⟩
    exact (idle_end hl hab q x).unique
      ((idle_end hl has q x).merge (idle_end hl hsb q _) has.2.1 hsb.2.1)
      (hl.trans_le q.band.1) hab q.input
  · intro M ε he
    obtain ⟨C,hC,h⟩ := idle_bound hl hle hT R M
    refine ⟨ε/C,div_pos he hC,?_⟩
    intro a b hab q x y hx hd
    exact (h hab q x y hx).trans_lt ((lt_div_iff₀' hC).mp hd)

variable {a b : ℝ}

theorem torus_schedule (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T)
    (hG : ∀ i, G i ∈ solenoidalFields)
    {D : Set L2} (hd : IsCompact D) (hv : ∀ x ∈ D, Velocity x)
    (Z : C(J,X)) (hz : ∀ j, Z j ∈ space (clock hl hle hT R (fun i => read (G i))))
    {g : Response J X (Parameters l L R T)}
    (h : Schedule (clock hl hle hT R (fun i => read (G i))) a b g) (he : 0 < ε) :
    ∃ u : J → ι → ℝ → ℝ, Controls a b u ∧ ∀ j, ∀ q : Parameters l L R T,
      ∀ x, view x ∈ D → ∃ U, Solution q.ν (b-a) (view x)
        (fun t => total q.F (fun i => representativeField (G i)) (u j) (a+t)) U ∧
        ordinaryL2Norm (U (b-a) - view (g j q (x + Z j))) < ε := by
  obtain ⟨K,hK,hmem⟩ := compact_view hd hv
  obtain ⟨u,hu,hs⟩ := h.initial_signals (torus_evolution hl hle hT R _)
    (torus_solutions hl hle hT R _) hK Z hz (div_pos he (sq_pos_of_pos period_pos))
  refine ⟨_,hu,fun j q x hx => ?_⟩
  obtain ⟨w,hw,hw'⟩ := hmem _ hx
  have hk : x ∈ K := injective_view hw' ▸ hw
  obtain ⟨y,⟨U,hU,eU⟩,hc⟩ := hs j q _ hk
  rw [physical_drive hG] at hU
  refine ⟨U,hU,?_⟩
  rw [eU,ordinaryL2Norm,← dist_eq_norm,dist_view,← mul_assoc,← sq]
  exact (lt_div_iff₀' (sq_pos_of_pos period_pos)).mp hc

end SingleControl.Theorems.Increments
