module
public import SingleControl.UniformPeriodicNets

/-! # Simultaneous affine corrections for the full viscosity band -/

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

abbrev Response := ℝ → X → ℝ → SmoothField

structure Prepared (L S C : ℝ) (Y : ℝ → SmoothField) (D : Set X) (η : ℝ)
    (V : Response) : Prop where
  equation : ∀ ν x, Affine (ν/period^2) S Y (V ν x)
  initial : ∀ ν x, x ∈ D → dist x (read (V ν x 0)) < η
  high : ∀ ν ∈ Icc 0 L, ∀ x ∈ D, ∀ t ∈ Icc 0 S, ‖realize 3 (V ν x t)‖ ≤ C

theorem affine_bound (h : Affine ν S Y V) (hS : 0 ≤ S) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Icc 0 S, ‖realize 3 (V t)‖ ≤ N := by
  have hc : ContinuousOn (fun t => realize 3 (V t)) (Icc 0 S) :=
    fun t ht => (h.deriv 3 t ht).continuousAt.continuousWithinAt
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨N,(norm_nonneg _).trans (hN _ (left_mem_Icc.mpr hS)),hN⟩

theorem prepare (hL : 0 ≤ L) (hy : Driven A S Y) (hS : 0 < S)
    (hK : IsCompact K) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V : Response, Prepared L S C Y K η V := by
  obtain ⟨D,hD,U,hu,hw⟩ := smooth_initial hy hS hK hη
  obtain ⟨Z,hz,he⟩ := Energy.Torus.affine
    (ConstructedSmoothEvolution.smoothForce 1 zero_lt_one) zero_le_one hS hy 0
    solenoidalFields.zero_mem
  obtain ⟨N,hN,hn⟩ := affine_bound hz hS.le
  let V : Response := fun ν x t => (ν/period^2) • Z t + (1:ℝ) • U x t
  refine ⟨(L/period^2)*N + D,by positivity,V,fun ν x =>
    (scaled_affine hz (ν/period^2)).inject (hu x) 1,?_,?_⟩
  · intro ν x hx
    simpa only [V,he,smul_zero,zero_add,one_smul] using (hw x hx).1
  intro ν hν x hx t ht
  have hv : 0 ≤ ν / period^2 := div_nonneg hν.1 (sq_nonneg _)
  dsimp only [V]
  rw [one_smul,map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv]
  exact add_le_add (mul_le_mul (div_le_div_of_nonneg_right hν.2 (sq_nonneg _))
    (hn t ht) (norm_nonneg _) (div_nonneg hL (sq_nonneg _))) ((hw x hx).2 t ht)

end SingleControl.UniformPeriodic
