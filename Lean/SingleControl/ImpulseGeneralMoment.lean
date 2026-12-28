module
public import SingleControl.ImpulseGeneralWall
public import SingleControl.ImpulseGeneralIncoming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Weak convergence of cumulative incoming moments -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T t γ δ β : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {q : ∀ n, Cut dom T T γ (h n) β C (p n) l (G n) (P n)}
  {w : ∀ n, κ n × Fin m → ℝ}

open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)
variable {Z : Correction J T} {Z' : ℕ → Correction J T}
   {c : ∀ n, Cells T (h n) (p n)} {d : ∀ n, κ n → Wall J}


/-- Cellwise second identity of imp:mom, including the sign of the outward normal. -/
def Incoming (f : Frame J) (A : Set Plane) (h : ℕ → ℝ)
    (d : ∀ n, κ n → Wall J) (s : ∀ n, κ n × Fin m → Scalar (interior A)) : Prop :=
  ∀ ξ : Plane → ℝ, ContDiff ℝ ∞ ξ → (∀ x ∈ frontier A, ξ x = 0) →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ ε n ∧ ∀ i,
    |(∑ k, ∫ x in interior A, ξ x * s n (i,k) x) +
      h n * (∫ r in Ico (0:ℝ) J, f.normal ξ r * d n i r)| ≤ ε n * h n

theorem incoming_smooth (tube : Tube f A E δ)
    (q : ∀ n, Cut dom T T γ (h n) β C (p n) l (G n) (P n))
    (c : ∀ n, Cells T (h n) (p n)) (hs : ∀ n, StepWall (c n) (d n) (Z' n))
    (hi : Incoming f A h d (fun n => (q n).incoming))
    (hh : Tendsto h atTop (𝓝 0)) (ht : t ∈ Icc 0 T) (v : TestSpace (interior A)) :
    Tendsto (fun n => fresh dom (p n) (q n).incoming t v - wallPrimitive tube dom (Z' n) t v)
      atTop (𝓝 0) := by
  obtain ⟨ξ,hξ,hz,hv⟩ := tube.test_stream dom v
  obtain ⟨ε,hε,he⟩ := hi ξ hξ hz
  let R := C*C*√(volume.real (interior A))*‖(v : Scalar (interior A))‖
  have hr : 0 ≤ R := by have := (q 0).nn; unfold R; positivity
  have hu : Tendsto (fun n => ε n*T + 2*(m*(R*h n))) atTop (𝓝 0) := by
    simpa using (hε.mul_const T).add (((hh.const_mul R).const_mul (m:ℝ)).const_mul 2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [he] with n hn
  rw [Real.norm_eq_abs,wallPrimitive_step tube dom ht (hs n)]
  refine (c n).prefix (ht.1.trans ht.2) t hr hn.1
    (fun i => incoming_bound (q n) i v) ?_
  intro i
  have h₁ (k) : ⟪recover dom ((q n).incoming (i,k)),recover dom v⟫_ℝ =
      -(∫ x in interior A, ξ x * (q n).incoming (i,k) x) := by
    rw [← hv,tube.packet_sign dom _ hz (EventuallyEq.rfl (f := ⇑((q n).incoming (i,k))))]
    simp only [mul_comm]
  have h₂ : wallLoad tube dom (d n i) v =
      ∫ r in Ico (0:ℝ) J, f.normal ξ r * d n i r := by
    rw [← hv,wallLoad_test tube dom _ hξ hz]
  simp only [h₁,h₂,Finset.sum_neg_distrib,neg_sub_left,abs_neg]
  rw [add_comm]
  exact hn.2 i

theorem wallPrimitive_weak (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hw : ∀ H : Correction J T →L[ℝ] ℝ,
      Tendsto (fun n => H (Z' n)) atTop (𝓝 (H Z)))
    (ht : t ∈ Icc 0 T) (v : Scalar (interior A)) :
    Tendsto (fun n => wallPrimitive tube dom (Z' n) t v) atTop (𝓝 (wallPrimitive tube dom Z t v)) := by
  have he (y : Correction J T) : (∫ r in (0:ℝ)..t,
      correction tube dom T y r (reconstruction dom.curl_bijective v)) =
      wallPrimitive tube dom y t v := by
    refine (wallPrimitive_curl tube dom y ht _).symm.trans ?_
    rw [curl_reconstruction]
  simpa only [he] using (WeakLoad.of_weak (correction tube dom T) hw).prefix
    (reconstruction dom.curl_bijective v) ht

theorem incoming_limit (tube : Tube f A E δ) (a : ∀ n, Prepared (q n) D L N)
    (c : ∀ n, Cells T (h n) (p n)) (hs : ∀ n, StepWall (c n) (d n) (Z' n))
    (hi : Incoming f A h d (fun n => (q n).incoming))
    (hw : ∀ H : Correction J T →L[ℝ] ℝ,
      Tendsto (fun n => H (Z' n)) atTop (𝓝 (H Z)))
    (hh : Tendsto h atTop (𝓝 0)) (ht : t ∈ Icc 0 T) (z : X (interior A)) :
    Tendsto (fun n => fresh dom (p n) (q n).incoming t (curl (interior A) z) -
      (∫ r in (0:ℝ)..t, correction tube dom T Z r z)) atTop (𝓝 0) := by
  let U := wallPrimitive tube dom Z t
  suffices hu : ∀ v, Tendsto (fun n => fresh dom (p n) (q n).incoming t v - U v)
      atTop (𝓝 0) by
    simpa only [U,wallPrimitive_curl tube dom Z ht z] using hu (curl (interior A) z)
  apply test_dense_limit
    (M := C*C*√(volume.real (interior A))*N + ‖U‖)
    (F := fun n v => fresh dom (p n) (q n).incoming t v - U v) dom.isOpen
  · refine Eventually.of_forall fun n x y => ?_
    rw [sub_sub_sub_comm,← map_sub,add_mul]
    refine (abs_sub _ _).trans (add_le_add (incoming_lip (a n) t x y) ?_)
    rw [← Real.norm_eq_abs]
    exact U.le_opNorm _
  intro v
  have hv := (wallPrimitive_weak tube dom hw ht v).sub_const (U v)
  simpa only [U,sub_self,sub_add_sub_cancel,zero_add] using
    (incoming_smooth tube q c hs hi hh ht v).add hv

end SingleControl.ImpulseGeneral
