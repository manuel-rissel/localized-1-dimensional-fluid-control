module

public import SingleControl.PulseConvergence

/-!
# The ordinary pulse limit in the nonlinear variational equation

For a fixed background load and prescribed bounded drift the actual
signed pulse terms in the auxiliary equation produce the effective wall
input in the limit. This conclusion assumes a family of auxiliary
solutions with the stated bounds and with the stated packet data.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 3200000

variable {L δ x y T Δ C K M B₀ : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {N : ℕ → ℕ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)} {l : VelocityInterpolation (interior A) K}
  {X₀ : H (interior A)} {F : Load (interior A) T}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}

theorem Tube.nonlinear_limit (tube : Tube f A E δ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y d φ δ) (hg : ∀ j, Continuous (d.rate j))
    (hx : 0 ≤ x) (hT : 0 ≤ T)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (q : ∀ n, Auxiliary dom T Δ (h n) C (d.slots (n := N n) x (h n) (h₀ n)) (Z n))
    (hvel : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hW : ∀ n, (q n).W = (q 0).W) (hid : ∀ n, (q n).moved = (q n).old)
    (u : ∀ n, Fin (N n) × Fin m → Flow)
    (hu : ∀ᶠ n in atTop, ∀ a, ForSlot f A Y (φ a.2) (d.slots x (h n) (h₀ n) a) (u n a))
    (hP : ∀ᶠ n in atTop, ∀ a, ⇑((q n).incoming a) =ᵐ[volume.restrict (interior A)]
      u n a (ListData.ending x (h n) a))
    (v : ℕ → V (interior A) T) (eq : ∀ n, (q n).Equation l X₀ (v n) (F+B (v n)))
    (hinit : X₀ ∈ Solenoidal (interior A)) (hB : Bounded B B₀)
    (hb : ∀ n, ‖(curl (interior A)).compLpL 2 (time T) (v n)‖ ≤ M) :
    ∃ (D : Fin m → Scalar (interior A) →L[ℝ] ℝ) (G : Load (interior A) T)
        (w : V (interior A) T),
      (∀ j, WallFunctional tube Y d φ j (D j)) ∧ Effective d D x y G ∧
      Solves l 1 X₀ B (F+G) w ∧
      Tendsto (fun n => (val (interior A)).compLpL 2 (time T) (v n)) atTop
        (𝓝 ((val (interior A)).compLpL 2 (time T) w)) ∧
      ∀ L : V (interior A) T →L[ℝ] ℝ, Tendsto (fun n => L (v n)) atTop (𝓝 (L w)) := by
  obtain ⟨D,hd,_,hi⟩ := tube.ordinary_prefix hY hφ hper hs hg hx hT h₀ hn ht q hvel hW hid u hu hP
  obtain ⟨G,hG⟩ := effective_exists (D := D) (T := T) (x := x) (y := y) hg
  have hc := Auxiliary.convergence q v eq hT hinit hB hvel hb G (by
    intro z t ht
    rw [hG.integral z ht]
    exact hi t ht _ _)
  obtain ⟨w,hw,h₁,h₂⟩ := hc
  exact ⟨D,G,w,hd,hG,hw,h₁,h₂⟩

end SingleControl.Pulse.Cartesian
