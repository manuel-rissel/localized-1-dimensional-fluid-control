module
public import SingleControl.MeshGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact and approximate changes in the primitive on a time interval -/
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
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Cone.Passive
open SingleControl.Pulse (primitive)

/-- The error on this interval is measured from the incoming value of
the prescribed primitive. The physical signal vanishes outside the interval. -/
structure Budget (a b : ℝ) (A B : L → ℝ → ℝ) (w e : ℝ) : Prop where
  program : ∃ J, Cone.Background b b J B ∧ J ⊆ Ioo a b
  total : ∀ y, primitive (B y) b = primitive (A y) b - primitive (A y) a + w
  bound : ∀ y t, t ∈ Icc a b →
    |primitive (B y) t - (primitive (A y) t - primitive (A y) a)| ≤ e

theorem local_primitive (h : Continuous α) (he : EqOn β (fun t => α (a+t)) (Icc 0 (b-a)))
    {t : ℝ} (ht : t ∈ Icc a b) :
    primitive β (t-a) = primitive α t - primitive α a := by
  have hm : EqOn β (fun t => α (a+t)) (uIcc 0 (t-a)) := by
    rw [uIcc_of_le (sub_nonneg.mpr ht.1)]
    exact he.mono (Icc_subset_Icc_right (by linarith [ht.2]))
  have hu := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (h.intervalIntegrable 0 a)
    (h.intervalIntegrable a t)
  unfold primitive
  rw [intervalIntegral.integral_congr hm,intervalIntegral.integral_comp_add_left α a,
    add_zero,add_sub_cancel]
  linarith

theorem budget_of_local {U : L → ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hA : ∀ y, Continuous (A y)) (hB : Cone.Background (b-a) (b-a) J B)
    (he : ∀ y, EqOn (U y) (fun t => A y (a+t)) (Icc 0 (b-a)))
    (ht : ∀ y, primitive (B y) (b-a) = primitive (U y) (b-a))
    (hp : ∀ y t, |primitive (B y) t - primitive (U y) t| < η) :
    Budget a b A (fun y => delay a (B y)) 0 η := by
  have hi := hB.inner
  rw [sub_self] at hi
  have hu := delay_background ha hB
  rw [add_sub_cancel] at hu
  refine ⟨⟨_,hu,?_⟩,?_,?_⟩
  · rintro _ ⟨t,ht',rfl⟩
    constructor <;> linarith [(hi ht').1,(hi ht').2]
  · intro y
    rw [delay_primitive ha hB,ht,local_primitive (hA y) (he y) (right_mem_Icc.mpr hab),add_zero]
  intro y t ht'
  rw [delay_primitive ha hB,← local_primitive (hA y) (he y) ht']
  exact (hp y _).le

end SingleControl.Mesh
