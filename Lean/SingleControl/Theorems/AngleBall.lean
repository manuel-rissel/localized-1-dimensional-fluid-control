module
public import SingleControl.Theorems.SmoothingMesh
public import SingleControl.CalibrationFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One common ball for the compact families -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {K₀ P : Type} [TopologicalSpace K₀] [TopologicalSpace P]
  [CompactSpace K₀] [CompactSpace P]
  {X : C(K₀,Solenoidal (interior A))} {J : C(K₀,Reset.Drive (interior A) T)}
  {α₀ β₀ : P → ℝ → ℝ} {φ : ℝ → ℝ} {η ε : ℝ}
  {G : C(P,Signals c T)} {Z : C(K₀ × P,Scalar (interior A))}
  {U R : P → Lp ℝ 2 (time T)} {I₀ J₀ : Set ℝ}
  {B₁ : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

/-- Representatives in time L² inherit the compact uniform bound. -/
theorem background_ball (ha : Cone.Background T T I₀ α₀)
    (hu : ∀ k, ⇑(U k) =ᵐ[time T] α₀ k) :
    ∃ D ≥ 0, ∀ k, ‖U k‖ ≤ D ∧ ∀ t ∈ Icc 0 T, |α₀ k t| ≤ D := by
  have hc := (isCompact_univ (X := P)).prod (isCompact_Icc (a := 0) (b := T))
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (joint ha).continuousOn
  let B := max 0 D
  have hB : 0 ≤ B := le_max_left _ _
  have he (k : P) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖α₀ k t‖ ≤ B :=
    (hD (k,t) ⟨mem_univ _,ht⟩).trans (le_max_right _ _)
  let C : ℝ := measureUnivNNReal (time T) ^ (2:ℝ≥0∞).toReal⁻¹ * B
  refine ⟨max B C,le_max_of_le_left hB,fun k => ⟨le_max_of_le_right ?_,?_⟩⟩
  · refine Lp.norm_le_of_ae_bound hB ?_
    filter_upwards [hu k,ae_restrict_mem measurableSet_Icc] with t ht h
    rw [ht]
    exact he k t h
  intro t ht
  rw [← Real.norm_eq_abs]
  exact le_max_of_le_left (he k t ht)

/-- The radius is chosen before both compact parameters. -/
theorem packet_ball (X : C(K₀,Solenoidal (interior A))) (J : C(K₀,Reset.Drive (interior A) T))
    (ha : Cone.Background T T I₀ α₀) (hb : Cone.Background T T J₀ β₀)
    (hu : ∀ k, ⇑(U k) =ᵐ[time T] α₀ k) (hr : ∀ k, ⇑(R k) =ᵐ[time T] β₀ k) :
    ∃ D ≥ 0, ∀ k p, ‖(X k).val‖ ≤ D ∧ ‖J k‖ ≤ D ∧ ‖U p‖ ≤ D ∧ ‖R p‖ ≤ D ∧
      ∀ t ∈ Icc 0 T, |α₀ p t| ≤ D := by
  obtain ⟨x,hx⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_subtype_val.comp X.continuous).continuousOn
  obtain ⟨j,hj⟩ := isCompact_univ.exists_bound_of_continuousOn J.continuous.continuousOn
  obtain ⟨u,hu₀,hu'⟩ := background_ball ha hu
  obtain ⟨r,_,hr'⟩ := background_ball hb hr
  refine ⟨max (max x j) (max u r),le_max_of_le_right (le_max_of_le_left hu₀),fun k p => ?_⟩
  exact ⟨le_max_of_le_left (le_max_of_le_left (hx k (mem_univ k))),
    le_max_of_le_left (le_max_of_le_right (hj k (mem_univ k))),
    le_max_of_le_right (le_max_of_le_left (hu' p).1),
    le_max_of_le_right (le_max_of_le_right (hr' p).1),
    fun t ht => le_max_of_le_right (le_max_of_le_left ((hu' p).2 t ht))⟩

end SingleControl.Calibration
