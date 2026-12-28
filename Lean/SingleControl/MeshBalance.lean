module
public import SingleControl.MeshGraft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrated dynamics along a suffix of the mesh -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

/-- Velocity balance on the suffix of a mesh. The indexed scalars
are the unmodified left limits before application of the fixed motion. -/
structure Balance (l : VelocityInterpolation Ω R) (D₀ : Load Ω T)
    (M : ℝ → Scalar Ω →L[ℝ] H Ω) (a : ℝ) (u : ℝ → X Ω) (U : ℝ → H Ω)
    (x y : H Ω) (τ : Fin n → ℝ) (d : Fin n → H Ω) : Prop where
  graph : MemLp u 2 (volume.restrict (Icc a T))
  load : MemLp (rate l D₀ M u) 2 (volume.restrict (Icc a T))
  start : U a = x
  finish : U T = y
  tangent : ∀ t ∈ Icc a T, U t ∈ Solenoidal Ω
  agrees : U =ᵐ[volume.restrict (Icc a T)] fun t => val Ω (u t)
  equation : ∀ t ∈ Icc a T, ∀ z, ⟪val Ω z,U t⟫_ℝ =
    ⟪val Ω z,x⟫_ℝ + (∫ r in a..t, rate l D₀ M u r z) +
    ∑ i, if τ i ≤ t then ⟪val Ω z,d i⟫_ℝ else 0

theorem integrals_join {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ → E →L[ℝ] ℝ}
    (hp : MemLp p 2 (volume.restrict (Icc a b)))
    (hq : MemLp q 2 (volume.restrict (Icc b T)))
    (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc b T) (z : E) :
    (∫ r in a..t, graft b p q r z) = (∫ r in a..b, p r z) + ∫ r in b..t, q r z := by
  have hu : MemLp (fun t => graft b p q t z) 2 (volume.restrict (Icc a T)) :=
    (graft_mem (E := E →L[ℝ] ℝ) hp hq).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ z)
  have hv : IntegrableOn (fun t => graft b p q t z) (Icc a T) := hu.integrable (by norm_num)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hv.mono_set (Icc_subset_Icc_right (ht.1.trans ht.2)))
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hv.mono_set (Icc_subset_Icc hab ht.2))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  apply congrArg₂ (· + ·)
  · rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (graft_prior a b p q)] with r hr
    rw [hr]
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [graft_right hr.1.le]

end SingleControl.Mesh
