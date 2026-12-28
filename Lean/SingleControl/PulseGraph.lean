module

public import SingleControl.PulseBalance

/-!
# Compactness for the graph representatives in the auxiliary equation
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1300000

variable {A Γ : Set Plane} {I : ℕ → Type*} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {T Δ C K M : ℝ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)}
  {l : VelocityInterpolation (interior A) K} {x : H (interior A)}
  {F : ℕ → Load (interior A) T}

theorem Auxiliary.compact_graph (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (u : ℕ → V (interior A) T)
    (eq : ∀ n, (q n).Equation l x (u n) (F n))
    (hT : 0 ≤ T) (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hb : ∀ n, ‖(curl (interior A)).compLpL 2 (time T) (u n)‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (w : V (interior A) T), StrictMono φ ∧
      Tendsto (fun n => (val (interior A)).compLpL 2 (time T) (u (φ n))) atTop
        (𝓝 ((val (interior A)).compLpL 2 (time T) w)) ∧
      ‖(curl (interior A)).compLpL 2 (time T) w‖ ≤ M ∧
      ∀ L : V (interior A) T →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L w)) := by
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hC := (q 0).weights.factor
  exact velocity_compact dom m hT hC u (fun n t => recover dom (Z n t)) hb
    (fun n => (eq n).represents) hs (fun i =>
      ⟨_,variationCost_nonneg dom hC _,fun n => (q n).mode_variation m i⟩)

theorem Auxiliary.bound_graph (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (u : ℕ → V (interior A) T) (eq : ∀ n, (q n).Equation l x (u n) (F n))
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C) (n : ℕ) :
    ∀ᵐ t ∂time T, ‖val (interior A) (u n t)‖ ≤ C := by
  filter_upwards [(eq n).represents,ae_restrict_mem measurableSet_Icc] with t h ht
  rw [h]
  exact hs n t ht

end SingleControl.Pulse.Cartesian
