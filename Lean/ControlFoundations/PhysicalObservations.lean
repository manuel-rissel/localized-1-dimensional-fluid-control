module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Projection
public import ControlFoundations.Momentum
public import FlowAnalysis.MainTheoremInterfaces

/-!
# Finite-dimensional observations on the physical torus

All pairings are taken in the real Hilbert space underlying the complex
component classes. The variations are limits of smooth divergence-free
fields with zero mean. An observation may contain constant fields: the
range of its restriction to the variations, rather than the whole space
of observations, is the parameter space for the correction.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PhysicalObservations

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev TorusSobolev PhysicalPhaseSpace PhysicalControlMomentum
open RealOrderPhysicalTrajectories
open scoped ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder

section Coordinates

variable (E : Submodule ℝ L2) [FiniteDimensional ℝ E]

/-- The real pairings with one basis of the observation space. -/
def P : L2 →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  ContinuousLinearMap.pi fun i => Momentum.observation ((Module.finBasis ℝ E i : E) : L2)

theorem sameProjection_iff (u v : L2) :
    SameProjection E u v ↔ P E u = P E v := by
  constructor
  · intro h
    funext i
    simpa only [P, ContinuousLinearMap.pi_apply, Momentum.observation_apply] using
      h _ (Module.finBasis ℝ E i).property
  · intro h e he
    let b := Module.finBasis ℝ E
    let F := (Momentum.observation u).comp E.subtypeL
    let G := (Momentum.observation v).comp E.subtypeL
    have eq : F = G := by
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro i
      change Momentum.observation u (b i) = Momentum.observation v (b i)
      have hi : Momentum.observation (b i) u = Momentum.observation (b i) v := congrFun h i
      rw [Momentum.observation_apply, Momentum.observation_apply] at hi
      exact hi
    have heq : Momentum.observation u e = Momentum.observation v e :=
      congrArg (fun f : E →L[ℝ] ℝ => f ⟨e, he⟩) eq
    exact heq

end Coordinates

/-- Smooth solenoidal variations on the unit torus, with the norm of Hᵐ. -/
def strong (m : ℕ) : Submodule ℝ (Sobolev (m : ℝ)) :=
  smoothStates m ⊓ (momentum m).ker

theorem mem_strong_iff (m : ℕ) (x : Sobolev (m : ℝ)) :
    x ∈ strong m ↔ ∃ v : SmoothField, v ∈ solenoidalFields ∧
      PhysicalMean.physicalMean v = 0 ∧ realize m v = x := by
  constructor
  · rintro ⟨hd,hm⟩
    obtain ⟨v,hv,rfl⟩ := (mem_smoothStates_iff m x).mp hd
    exact ⟨v,hv,(momentum_realize_zero_iff m v).mp hm,rfl⟩
  · rintro ⟨v,hv,hm,rfl⟩
    exact ⟨realize_mem_smoothStates m v hv,(momentum_realize_zero_iff m v).mpr hm⟩

/-- Return from the unit cell to the torus of period 2π with the physical
velocity scaling. The codomain is the L² space of the independent statement. -/
def realization (m : ℕ) : Sobolev (m : ℝ) →L[ℝ] L2 :=
  ((PeriodRealSobolev.inclusion period_pos (m : ℝ) (Nat.cast_nonneg m)).restrictScalars ℝ).comp
    (PeriodRealSobolev.rescale period_pos (m : ℝ))

def physical (v : SmoothField) : L2 :=
  PeriodL2.smooth period_pos (PeriodGeometry.rescale period_pos v)

theorem realization_realize (m : ℕ) (v : SmoothField) :
    realization m (realize m v) = physical v := by
  change (PeriodRealSobolev.rescale period_pos (m : ℝ) (realize m v)).val = _
  rw [← realizeReal_nat, ← PeriodRealSobolev.realize_rescale,
    PeriodRealSobolev.realize_underlying]
  rfl

theorem physical_sub (v w : SmoothField) :
    physical (v-w) = physical v - physical w := by
  simp only [← realization_realize 0, map_sub]

theorem physical_add (v w : SmoothField) :
    physical (v+w) = physical v + physical w := by
  simp only [← realization_realize 0, map_add]

/-- This definition does not depend on the choice of the strong norm. -/
def regular : Submodule ℝ L2 :=
  (strong 0).map (realization 0).toLinearMap

theorem mem_regular_iff (u : L2) :
    u ∈ regular ↔ ∃ v : SmoothField, v ∈ solenoidalFields ∧
      PhysicalMean.physicalMean v = 0 ∧ physical v = u := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨v,hv,hm,rfl⟩ := (mem_strong_iff 0 x).mp hx
    exact ⟨v,hv,hm,(realization_realize 0 v).symm⟩
  · rintro ⟨v,hv,hm,rfl⟩
    exact ⟨realize 0 v,(mem_strong_iff 0 _).mpr ⟨v,hv,hm,rfl⟩,realization_realize 0 v⟩

def variations : Submodule ℝ L2 := regular.topologicalClosure

theorem realization_regular (m : ℕ) (x : Sobolev (m : ℝ)) (hx : x ∈ strong m) :
    realization m x ∈ regular := by
  obtain ⟨v,hv,hm,rfl⟩ := (mem_strong_iff m x).mp hx
  exact (mem_regular_iff _).mpr ⟨v,hv,hm,(realization_realize m v).symm⟩

def inclusion (m : ℕ) : strong m →L[ℝ] variations :=
  (realization m).restrict (fun x hx => regular.le_topologicalClosure (realization_regular m x hx))

theorem inclusion_dense (m : ℕ) : DenseRange (inclusion m) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have h : (x : L2) ∈ closure (regular : Set L2) := x.property
  obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp h ε hε
  obtain ⟨v,hv,hm,rfl⟩ := (mem_regular_iff _).mp hu
  let y : strong m := ⟨realize m v,(mem_strong_iff _ _).mpr ⟨v,hv,hm,rfl⟩⟩
  refine ⟨inclusion m y,⟨y,rfl⟩,?_⟩
  change dist (x : L2) (realization m (realize m v)) < ε
  rwa [realization_realize]

/-- Restrict the observation before taking the range. This includes the
case in which some or all of the observations are conserved quantities. -/
def restricted (E : Submodule ℝ L2) [FiniteDimensional ℝ E] :=
  (P E).domRestrict variations

/-- A continuous simultaneous correction of all compatible observations
by smooth mean-zero solenoidal fields, bounded even in the Hᵐ norm. -/
theorem exists_correction (m : ℕ) (E : Submodule ℝ L2) [FiniteDimensional ℝ E] :
    ∃ R : (restricted E).range →L[ℝ] strong m,
      ∀ p, P E (realization m (R p)) = p.val := by
  have hs : Function.Surjective (restricted E).rangeRestrict := by
    intro p
    obtain ⟨u,hu⟩ := p.property
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨R,hR⟩ := Projection.exists_regular_lift (inclusion m) (inclusion_dense m)
    (restricted E).rangeRestrict hs
  exact ⟨R,fun p => congrArg Subtype.val (hR p)⟩

end ControlFoundations.PhysicalObservations
