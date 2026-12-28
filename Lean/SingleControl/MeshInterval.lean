module
public import SingleControl.MeshRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A segment of the integrated equation in absolute time -/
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

open SingleControl.Pulse.Cartesian
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

/-- Integrated evolution between two consecutive impulse times. All
quantities, including the right hand side, are on the original clock. -/
structure IntervalLaw (l : VelocityInterpolation Ω R) (D₀ : Load Ω T)
    (M : ℝ → Scalar Ω →L[ℝ] H Ω) (a b : ℝ)
    (u : ℝ → X Ω) (U : ℝ → H Ω) (x y : H Ω) : Prop where
  graph : MemLp u 2 (volume.restrict (Icc a b))
  load : MemLp (rate l D₀ M u) 2 (volume.restrict (Icc a b))
  start : U a = x
  finish : U b = y
  continuous : ContinuousOn U (Icc a b)
  tangent : ∀ t ∈ Icc a b, U t ∈ Solenoidal Ω
  agrees : U =ᵐ[volume.restrict (Icc a b)] fun t => val Ω (u t)
  equation : ∀ t ∈ Icc a b, ∀ z, ⟪val Ω z,U t⟫_ℝ =
    ⟪val Ω z,x⟫_ℝ + ∫ r in a..t, rate l D₀ M u r z

theorem unshift_mem {E : Type} [NormedAddCommGroup E] {p q : ℝ → E}
    (h : MemLp p 2 (time (b-a))) (he : p =ᵐ[time (b-a)] fun r => q (a+r)) :
    MemLp q 2 (volume.restrict (Icc a b)) := by
  refine (h.comp_measurePreserving (unshift a b)).ae_eq ?_
  filter_upwards [(unshift a b).quasiMeasurePreserving.ae he] with t ht
  simpa only [Function.comp_apply,add_sub_cancel] using ht

theorem from_path {v : V Ω (b-a)} {d : Load Ω (b-a)}
    (h : Path l 1 x.val v d U) (he : U (b-a) = y)
    (hr : rhs l 1 v d =ᵐ[time (b-a)]
      fun t => rate l D₀ M (fun s => v (s-a)) (a+t)) :
    IntervalLaw l D₀ M a b (fun t => v (t-a)) (fun t => U (t-a)) x.val y := by
  have hu := unshift a b
  have hm : MapsTo (fun t => t-a) (Icc a b) (Icc 0 (b-a)) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  refine ⟨(Lp.memLp v).comp_measurePreserving hu,?_,by rw [sub_self,h.initial],he,
    h.continuous.comp (continuous_id.sub continuous_const).continuousOn hm,
    fun t ht => h.tangent _ (hm ht),hu.quasiMeasurePreserving.ae h.agrees,?_⟩
  · exact unshift_mem h.dual hr
  intro t ht z
  have hi := interval_congr (hr.mono (fun r hr => congrArg (fun p => p z) hr)) (hm ht)
  change ⟪val Ω z,U (t-a)⟫_ℝ = _
  rw [h.equation _ (hm ht)]
  apply congrArg (_ + ·)
  refine hi.trans ?_
  rw [intervalIntegral.integral_comp_add_left (fun r => rate l D₀ M (fun s => v (s-a)) r z) a,
    add_zero,add_sub_cancel]

end SingleControl.Mesh
