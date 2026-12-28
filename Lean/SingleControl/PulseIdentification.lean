module

public import SingleControl.PulseGraph
public import SingleControl.PulsePassage

/-!
# Identification of the nonlinear auxiliary limit

The equation includes a fixed background load, a bounded linear
operator on the velocity graph, and an impulse contribution. The
latter is required to converge only in cumulative scalar pairings.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1400000

variable {A Γ : Set Plane} {I : ℕ → Type*} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {T Δ C K M : ℝ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)}
  {l : VelocityInterpolation (interior A) K} {x : H (interior A)}
  {F : Load (interior A) T} {B : V (interior A) T →L[ℝ] Load (interior A) T}

theorem Auxiliary.identify (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (u : ℕ → V (interior A) T)
    (eq : ∀ n, (q n).Equation l x (u n) (F+B (u n)))
    (hT : 0 ≤ T) (hx : x ∈ Solenoidal (interior A))
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hb : ∀ n, ‖(curl (interior A)).compLpL 2 (time T) (u n)‖ ≤ M)
    (D : Load (interior A) T)
    (hi : ∀ z : X (interior A), ∀ t ∈ Icc 0 T,
      Tendsto (fun n => (q n).prefixJump t (curl (interior A) z) -
        (q n).prefixFlux t (testGradient z)) atTop (𝓝 (∫ r in (0:ℝ)..t, D r z))) :
    ∃ (φ : ℕ → ℕ) (w : V (interior A) T), StrictMono φ ∧
      Tendsto (fun n => (val (interior A)).compLpL 2 (time T) (u (φ n))) atTop
        (𝓝 ((val (interior A)).compLpL 2 (time T) w)) ∧
      (∀ L : V (interior A) T →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L w))) ∧
      Solves l 1 x B (F+D) w := by
  obtain ⟨φ,w,hφ,hv,_,hg⟩ := compact_graph q u eq hT hs hb
  refine ⟨φ,w,hφ,hv,hg,?_⟩
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hd (L : Load (interior A) T →L[ℝ] ℝ) :
      Tendsto (fun n => L (F+B (u (φ n)))) atTop (𝓝 (L (F+B w))) := by
    simpa only [map_add,ContinuousLinearMap.comp_apply] using
      (hg (L.comp B)).const_add (L F)
  let J (n : ℕ) (i : m.ι) (t : ℝ) :=
    (q (φ n)).prefixJump t (curl (interior A) (dom.modeJet m i)) -
      (q (φ n)).prefixFlux t (testGradient (dom.modeJet m i))
  have hu := passage dom m l 1 hT hx (u ∘ φ) w
    (fun n => F+B (u (φ n))) (F+B w) D
    (fun n => bound_graph q u eq hs (φ n)) (fun n => hb (φ n)) hv hg hd J
    (fun i t ht => (hi (dom.modeJet m i) t ht).comp hφ.tendsto_atTop)
    (fun n => (eq (φ n)).modes m)
  rw [add_right_comm] at hu
  exact hu

end SingleControl.Pulse.Cartesian
