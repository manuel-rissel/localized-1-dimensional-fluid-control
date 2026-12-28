module

public import SingleControl.PulseIdentification
public import SingleControl.ConeStability

/-!
# Convergence of the full sequence for fixed background data

The stability estimate in the velocity space identifies all limit
points. The subsequence criterion yields strong velocity convergence
and weak graph convergence along the original sequence.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1400000

theorem by_subsequences {W : Type*} [TopologicalSpace W] {u : ℕ → W} {a : W}
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ σ : ℕ → ℕ, Tendsto (fun n => u (φ (σ n))) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  by_contra hn
  obtain ⟨S,hS,hs⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  choose φ hφ hbad using frequently_atTop.mp hs
  obtain ⟨σ,hσ⟩ := h φ (tendsto_atTop_mono hφ tendsto_id)
  obtain ⟨k,hk⟩ := (hσ.eventually hS).exists
  exact hbad (σ k) hk

theorem unique_graph {Ω Γ : Set Plane} {T K B₀ : ℝ} {l : VelocityInterpolation Ω K}
    {x : H Ω} {F : Load Ω T} {B : V Ω T →L[ℝ] Load Ω T} {u w : V Ω T}
    (dom : Domain Ω Γ) (hT : 0 ≤ T) (hB : Bounded B B₀)
    (a : Solves l 1 x B F u) (b : Solves l 1 x B F w) : u = w := by
  have he := a.bound b dom hT zero_lt_one hB
  have h₀ : ‖(0 : H Ω)‖ = 0 := norm_zero
  have h₁ : ‖(0 : Load Ω T)‖ = 0 := norm_zero
  rw [sub_self,sub_self,h₀,h₁,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,add_zero,mul_zero] at he
  by_contra hn
  exact (mul_pos (δ_pos dom zero_lt_one)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))).not_ge he

variable {A Γ : Set Plane} {I : ℕ → Type*} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {T Δ C K M B₀ : ℝ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)}
  {l : VelocityInterpolation (interior A) K} {x : H (interior A)}
  {F : Load (interior A) T} {B : V (interior A) T →L[ℝ] Load (interior A) T}

theorem Auxiliary.convergence (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (u : ℕ → V (interior A) T)
    (eq : ∀ n, (q n).Equation l x (u n) (F+B (u n)))
    (hT : 0 ≤ T) (hx : x ∈ Solenoidal (interior A)) (hB : Bounded B B₀)
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hb : ∀ n, ‖(curl (interior A)).compLpL 2 (time T) (u n)‖ ≤ M)
    (D : Load (interior A) T)
    (hi : ∀ z : X (interior A), ∀ t ∈ Icc 0 T,
      Tendsto (fun n => (q n).prefixJump t (curl (interior A) z) -
        (q n).prefixFlux t (testGradient z)) atTop (𝓝 (∫ r in (0:ℝ)..t, D r z))) :
    ∃ w : V (interior A) T, Solves l 1 x B (F+D) w ∧
      Tendsto (fun n => (val (interior A)).compLpL 2 (time T) (u n)) atTop
        (𝓝 ((val (interior A)).compLpL 2 (time T) w)) ∧
      ∀ L : V (interior A) T →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L w)) := by
  obtain ⟨_,w,_,_,_,hw⟩ := identify q u eq hT hx hs hb D hi
  have sub (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) := identify
    (I := fun n => I (φ n)) (p := fun n => p (φ n)) (Z := Z ∘ φ) (h := h ∘ φ)
    (fun n => q (φ n)) (u ∘ φ) (fun n => eq (φ n)) hT hx
    (fun n => hs (φ n)) (fun n => hb (φ n)) D
    (fun z t ht => (hi z t ht).comp hφ)
  refine ⟨w,hw,by_subsequences ?_,?_⟩
  · intro φ hφ
    obtain ⟨σ,v,_,hv,_,hs'⟩ := sub φ hφ
    rw [← unique_graph dom hT hB hs' hw]
    exact ⟨σ,hv⟩
  · intro L
    apply by_subsequences
    intro φ hφ
    obtain ⟨σ,v,_,_,hg,hs'⟩ := sub φ hφ
    rw [← unique_graph dom hT hB hs' hw]
    exact ⟨σ,hg L⟩

end SingleControl.Pulse.Cartesian
