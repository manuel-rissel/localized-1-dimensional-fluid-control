module
public import SingleControl.CalibrationDualSamples
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Signed sampling from the kinetic and pre-jump bounds -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1650000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}
variable {a b t μ : ℝ} {w : Cone.Rough.V (interior A) T} {M N : Scalar (interior A) →L[ℝ] H (interior A)}
variable {m : ℕ → ℕ} {p : ∀ n, Fin (m n) → Slot}
  {Δ h : ℕ → ℝ} {F : ℕ → Load (interior A) T} {D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {L δ : ℝ} {E : Set Plane} {f : Frame L} {V : Plane → Plane}
  (g : ∀ n, Cut dom T (Δ n) γ (h n) β C (p n) l (F n) (D' n))
variable {hd : C ≤ D} {hs : ∀ n, D*h n ≤ 1} {hc : ∀ n, (g n).Control D}
  {R : ℝ}

theorem sampling (ha : 0 ≤ a) (hb : b ≤ T) (hh : Tendsto h atTop (𝓝 0))
    (hn : ∀ n, a + m n * h n = b)
    (hj : ∀ n i, (p n i).stop ∈ Ioc (a+h n*i.val) (a+h n*i.val+h n))
    (hm : ∀ n i, (∫ r in times (p n i).stop (p n i).r, (g n).σ i r) = μ*h n)
    (hp : ∀ n, Mesh.PriorValues (g n))
    (hw : ∀ n, (Cut.grid (hc n) hd (hs n)).Controlled L R) :
    Sampling g a b μ := by
  intro φ hφ w hz t ht d
  have h₀ := hh.comp hφ
  have h₁ := integrated_weak hz ha hb t
  have old (d : Scalar (interior A)) :
      Tendsto (fun n => weighted (p (φ n)) (g (φ n)).old (h (φ n)) t d) atTop
        (𝓝 (integrated a b t w d)) := by
    refine dual_limit dom (C := 2*R) ?_ (integrated_bound ha hb t w) ?_ d
    · intro n d e
      rw [weighted_sub]
      exact weighted_bound (hw (φ n)).weights (hp (φ n)).estimate _ _
    intro v
    let X := Grid.cost dom D R v + L*‖recover dom v‖
    have he : Tendsto (fun n => h (φ n)*X) atTop (𝓝 0) := by simpa using h₀.mul_const X
    exact compare_limits (h₁ _) he (fun n => Cut.quadrature (hw (φ n)) (hp (φ n))
      ha hb (hn (φ n)) (hj (φ n)) v ht)

  refine ⟨old d,dual_limit dom (C := C*(2*R)) (fun n => (g (φ n)).sample_lip
    (hw (φ n)).weights t) (signed_lip (μ := μ) (t := t) ha hb w) ?_ d⟩
  intro v
  let X := Grid.cost dom D R v + L*‖recover dom v‖
  have he : Tendsto (fun n => C*h (φ n)*X) atTop (𝓝 0) := by
    simpa using (h₀.const_mul C).mul_const X
  refine compare_limits ((old _).const_mul μ) he (fun n => ?_)
  rw [abs_sub_comm]
  exact Cut.signed_error (hw (φ n)) (hp (φ n)) (hm (φ n)) v ht

end SingleControl.Calibration
