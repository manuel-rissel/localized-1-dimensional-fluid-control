module

public import SingleControl.PulseDriftTest
public import SingleControl.PulseWeakPoisson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing of the signed drift against L² spatial tests

First the zero-area cancellation is applied to smooth compactly
supported tests. Their vorticity pairing is the negative pairing of
velocity with the rotated gradient. The sampled estimate then extends
the conclusion by density to general L² tests.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {κ : Type*} {l : Filter κ} {I : κ → Type*}
  [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot} {T Δ R C M L : ℝ}
  {Z : κ → ℝ → Scalar Ω} {ρ : ℝ → ℝ} {A : ∀ n, I n → ℝ} {B : κ → ℝ}

theorem recover_grad (dom : Domain Ω Γ) (z : Scalar Ω) (η : TestSpace Ω) :
    ⟪z,(η : Scalar Ω)⟫_ℝ = -⟪recover dom z,turnField Ω (testGrad Ω η)⟫_ℝ := by
  obtain ⟨G,hw,he⟩ := potential_weak dom z
  rw [he,turnField_inner,real_inner_comm _ G,hw.equation,neg_neg,real_inner_comm]

/-- Density argument reusable for the drift and the old-fluid jumps. -/
theorem test_dense_limit (ho : IsOpen Ω) {F : κ → Scalar Ω → ℝ}
    (hb : ∀ᶠ n in l, ∀ η ζ, |F n η - F n ζ| ≤ M * ‖η - ζ‖)
    (hd : ∀ η : TestSpace Ω, Tendsto (fun n => F n η) l (𝓝 0)) (ξ : Scalar Ω) :
    Tendsto (fun n => F n ξ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h : 0 < |M| + 1 := by positivity
  obtain ⟨η,hη⟩ := Metric.denseRange_iff.mp (testSpace_dense ho) ξ
    (ε / 2 / (|M| + 1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ h] at hη
  change ‖ξ - (η : Scalar Ω)‖ * (|M|+1) < ε / 2 at hη
  filter_upwards [hb,Metric.tendsto_nhds.mp (hd η) (ε/2) (by positivity)] with n hn ht
  rw [Real.dist_eq,sub_zero] at ht ⊢
  have he : M * ‖ξ-(η : Scalar Ω)‖ < ε/2 :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)).trans_lt (by rwa [mul_comm])
  rw [← sub_add_cancel (F n ξ) (F n η)]
  exact (abs_add_le _ _).trans_lt (by linarith [(hn _ _).trans_lt he])

theorem drift_limit (ho : IsOpen Ω)
    (hd : ∀ᶠ n in l, DriftData T Δ C R (p n) ρ (Z n) (A n))
    (hb : Tendsto B l (𝓝 0)) (hm : ∀ᶠ n in l, 0 ≤ B n ∧ ∀ i, (p n i).bound ≤ B n)
    (hv : ∀ η : TestSpace Ω, ∃ V, ∀ᶠ n in l,
      Variation T V (fun t => ρ t * ⟪Z n t,(η : Scalar Ω)⟫_ℝ)) (ξ : Scalar Ω) :
    Tendsto (fun n => drift T (p n) ρ (Z n) ξ) l (𝓝 0) := by
  apply test_dense_limit (M := C*R) (F := fun n => drift T (p n) ρ (Z n)) ho
  · filter_upwards [hd] with n hn
    intro η ζ
    rw [mul_assoc]
    exact hn.diff η ζ
  intro η
  obtain ⟨V,hV⟩ := hv η
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : Tendsto (fun n => B n * V) l (𝓝 0) := by simpa using hb.mul_const V
  filter_upwards [hd,hm,hV,he.eventually (gt_mem_nhds hε)] with n d hs hv' h
  rw [Real.dist_eq,sub_zero]
  exact (d.cancel η hs.1 hs.2 hv').trans_lt h

/-- A formulation in terms of velocity. The test ξ may be any L²
function, in particular the derivative of a smooth test along the drift. -/
theorem drift_limit_velocity (dom : Domain Ω Γ)
    (hd : ∀ᶠ n in l, DriftData T Δ C R (p n) ρ (Z n) (A n))
    (hb : Tendsto B l (𝓝 0)) (hm : ∀ᶠ n in l, 0 ≤ B n ∧ ∀ i, (p n i).bound ≤ B n)
    (hl : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → |ρ y - ρ x| ≤ L * (y-x))
    (hu : ∀ᶠ n in l, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ M)
    (hv : ∀ η : TestSpace Ω, ∃ V, ∀ᶠ n in l, Variation T V
      (fun t => ⟪recover dom (Z n t),turnField Ω (testGrad Ω η)⟫_ℝ)) (ξ : Scalar Ω) :
    Tendsto (fun n => drift T (p n) ρ (Z n) ξ) l (𝓝 0) := by
  refine drift_limit dom.isOpen hd hb hm ?_ ξ
  intro η
  obtain ⟨V,hV⟩ := hv η
  refine ⟨R*V + L*T*(M * ‖turnField Ω (testGrad Ω η)‖),?_⟩
  filter_upwards [hd,hV,hu] with n d h hμ
  simp only [recover_grad dom]
  apply h.neg.multiplier _ ((abs_nonneg _).trans (d.size 0 (left_mem_Icc.mpr d.pos))) d.size hl
  intro t ht
  rw [abs_neg,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hμ t ht) (norm_nonneg _))

end SingleControl.Pulse.Cartesian
