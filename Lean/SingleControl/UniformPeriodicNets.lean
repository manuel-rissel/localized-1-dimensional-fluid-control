module
public import SingleControl.UniformPeriodicArc

/-! # Compact nets of smooth correctors for arbitrary incoming velocities -/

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

open CoreTransportSobolev (projectedMixed projectedMixed_smul_right)
open Energy.Torus (smooth_homogeneous)

theorem scaled_affine (hv : Affine 1 S Y V) (c : ℝ) :
    Affine c S Y (fun t => c • V t) := by
  refine ⟨fun t ht => solenoidalFields.smul_mem _ (hv.sol _ ht),?_⟩
  intro n t ht
  have he : projectedMixed n (Y t) (c • V t : SmoothField) (smooth _) (smooth _) (periodic _)
      (periodic _) = c • projectedMixed n (Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _) :=
    projectedMixed_smul_right n _ _ (smooth _) (smooth _) (periodic _) (periodic _) _
  have hd := (hv.deriv n t ht).const_smul c
  rw [smul_sub,smul_smul,mul_neg_one] at hd
  simp only [map_smul,he]
  exact hd

theorem homogeneous_bound (h : Homogeneous S Y Z) (hS : 0 ≤ S) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Icc 0 S, ‖realize 3 (Z t)‖ ≤ N := by
  have hc : ContinuousOn (fun t => realize 3 (Z t)) (Icc 0 S) :=
    fun t ht => (h.deriv 3 t ht).continuousAt.continuousWithinAt
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨N,(norm_nonneg _).trans (hN _ (left_mem_Icc.mpr hS)),hN⟩

theorem smooth_initial (hy : Driven A S Y) (hS : 0 < S) (hK : IsCompact K)
    (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ W : X → ℝ → SmoothField,
      (∀ x, Homogeneous S Y (W x)) ∧
      ∀ x ∈ K, dist x (read (W x 0)) < η ∧ ∀ t ∈ Icc 0 S, ‖realize 3 (W x t)‖ ≤ C := by
  classical
  obtain ⟨D,hd,he⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded _ (half_pos hη)
  choose p hp hxp using fun x : X => approximate x (half_pos hη)
  choose U hu eu using fun x => smooth_homogeneous hS hy (hp x)
  choose B _ hb using fun x => homogeneous_bound (hu x) hS.le
  obtain ⟨C,hC⟩ := (hd.image B).isBounded.exists_norm_le
  have hex (x : X) (hx : x ∈ K) : ∃ y ∈ D, dist x y < η/2 := by
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (he hx)
    exact ⟨y,hy,Metric.mem_ball.mp hy'⟩
  let c : X → X := fun x => if hx : x ∈ K then (hex x hx).choose else x
  refine ⟨max C 0,le_max_right _ _,fun x => U (c x),fun x => hu _,?_⟩
  intro x hx
  have hcx : c x ∈ D ∧ dist x (c x) < η/2 := by
    rw [show c x = _ from dite_eq_left hx]
    exact (hex x hx).choose_spec
  dsimp only
  rw [eu,read_state (hp (c x))]
  refine ⟨(dist_triangle _ (c x) _).trans_lt
    ((add_lt_add hcx.2 (hxp _)).trans_eq (add_halves η)),?_⟩
  intro t ht
  have h : B (c x) ≤ C := (le_abs_self _).trans
    ((Real.norm_eq_abs _).ge.trans (hC _ (mem_image_of_mem B hcx.1)))
  exact (hb _ t ht).trans (h.trans (le_max_left _ _))

end SingleControl.UniformPeriodic
