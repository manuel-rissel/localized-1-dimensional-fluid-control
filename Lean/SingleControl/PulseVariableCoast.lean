module

public import SingleControl.PulseAuxiliaryFree
public import SingleControl.PulseVariableTerminal

/-!
# Endpoint convergence for an auxiliary equation with ordinary impulses
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough

set_option maxHeartbeats 1100000

variable {A Γ : Set Plane} {I : ℕ → Type*} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {T Δ C K x y b : ℝ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)}
  {l : VelocityInterpolation (interior A) K} {X₀ : H (interior A)}
  {F G : Load (interior A) T} {B : V (interior A) T →L[ℝ] Load (interior A) T}
  {f : Lp (H (interior A)) 2 (time T)}
  {X' : ℕ → H (interior A)} {F' : ℕ → Load (interior A) T}
  {B' : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {f' : ℕ → Lp (H (interior A)) 2 (time T)}
  {m : ℕ} {d : ListData m} {D : Fin m → Scalar (interior A) →L[ℝ] ℝ}

theorem Auxiliary.variable_terminal (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (u : ℕ → V (interior A) T) (eq : ∀ n, (q n).Equation l (X' n) (u n) (F' n+B' n (u n)))
    (hf : Tendsto f' atTop (𝓝 f))
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hb : 0 < b) (ht : b < T) (hy : y < b)
    (hend : ∀ n i, (p n i).stop ≤ b)
    (hfree' : ∀ n w, BodyOnly b (F' n+B' n w) (f' n))
    (hfree : ∀ w, BodyOnly b (F+B w) f)
    {w : V (interior A) T} {W : ℝ → H (interior A)} (hG : Effective d D x y G)
    (hw : Path l 1 X₀ w (F+G+B w) W)
    (hv : Tendsto (fun n => (val (interior A)).compLpL 2 (time T) (u n)) atTop
      (𝓝 ((val (interior A)).compLpL 2 (time T) w))) :
    ∃ z : X (interior A), val (interior A) z = W T ∧
      Tendsto (fun n => reconstruction dom.curl_bijective (Z n T)) atTop (𝓝 z) := by
  have ha (n : ℕ) := (eq n).final hb.le (hfree' n (u n)) (hs n) (hend n)
  have he : BodyOnly b (F+G+B w) f := by
    rw [add_right_comm]
    exact hG.body hb.le hy (hfree w)
  obtain ⟨h₁,h₂,h₃⟩ := variable_terminal_convergence dom hb ht hf ha (path_final hw hb.le he) hv
  refine ⟨_,h₁,h₃.congr' (Eventually.of_forall fun n => ?_)⟩
  exact val_injective dom.isOpen (h₂ n)

end SingleControl.Pulse.Cartesian
