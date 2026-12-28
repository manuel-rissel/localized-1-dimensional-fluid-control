module

public import SingleControl.PulseDriftLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ordinary drift cancellation using tests from the energy space

The range of the Dirichlet inverse is dense. Testing there makes the
scalar pairing directly accessible to the dual velocity estimate.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {κ : Type*} {l : Filter κ} {I : κ → Type*}
  [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot} {T Δ R C M L : ℝ}
  {Z : κ → ℝ → Scalar Ω} {ρ : ℝ → ℝ} {A : ∀ n, I n → ℝ} {B : κ → ℝ}

theorem potential_dense (dom : Domain Ω Γ) : DenseRange (potentialMap dom) := by
  change Dense (↑(LinearMap.range (potentialMap dom).toLinearMap) : Set (Scalar Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro w hw
  have h := Submodule.inner_right_of_mem_orthogonal
    (show potentialMap dom w ∈ LinearMap.range (potentialMap dom).toLinearMap from ⟨w,rfl⟩) hw
  rw [potential_pairing,neg_eq_zero,inner_self_eq_zero] at h
  have hr : reconstruction dom.curl_bijective w = 0 :=
    val_injective dom.isOpen (h.trans (map_zero (val Ω)).symm)
  rw [Submodule.mem_bot,← curl_reconstruction dom.curl_bijective w,hr,map_zero]

theorem drift_limit_dual (dom : Domain Ω Γ)
    (hd : ∀ᶠ n in l, DriftData T Δ C R (p n) ρ (Z n) (A n))
    (hb : Tendsto B l (𝓝 0)) (hm : ∀ᶠ n in l, 0 ≤ B n ∧ ∀ i, (p n i).bound ≤ B n)
    (hl : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → |ρ y - ρ x| ≤ L * (y-x))
    (hu : ∀ᶠ n in l, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ M)
    (hv : ∀ w : Scalar Ω, ∃ V, ∀ᶠ n in l, Variation T V
      (fun t => ⟪recover dom (Z n t),recover dom w⟫_ℝ)) (ξ : Scalar Ω) :
    Tendsto (fun n => drift T (p n) ρ (Z n) ξ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h : 0 < |C*R| + 1 := by positivity
  obtain ⟨w,hw⟩ := Metric.denseRange_iff.mp (potential_dense dom) ξ
    (ε / 2 / (|C*R| + 1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ h] at hw
  have he : C*R * ‖ξ-potentialMap dom w‖ < ε/2 :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)).trans_lt (by rwa [mul_comm])
  obtain ⟨V,hV⟩ := hv w
  let Q := R*V + L*T*(M * ‖recover dom w‖)
  have ht : Tendsto (fun n => B n * Q) l (𝓝 0) := by simpa using hb.mul_const Q
  filter_upwards [hd,hm,hu,hV,ht.eventually (gt_mem_nhds (half_pos hε))] with n d hs hμ h' hε'
  have ha : Variation T Q (fun t => ρ t * ⟪Z n t,potentialMap dom w⟫_ℝ) := by
    have hh (t : ℝ) : ⟪Z n t,potentialMap dom w⟫_ℝ =
        -⟪recover dom (Z n t),recover dom w⟫_ℝ := by
      rw [real_inner_comm,potential_pairing,real_inner_comm]
    simp only [hh]
    apply h'.neg.multiplier _ ((abs_nonneg _).trans (d.size 0 (left_mem_Icc.mpr d.pos))) d.size hl
    intro t ht
    rw [abs_neg,← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hμ t ht) (norm_nonneg _))
  have h₁ := (d.cancel _ hs.1 hs.2 ha).trans_lt hε'
  rw [mul_assoc] at he
  have h₂ := (d.diff ξ (potentialMap dom w)).trans_lt he
  rw [Real.dist_eq,sub_zero,← sub_add_cancel (drift T (p n) ρ (Z n) ξ)
    (drift T (p n) ρ (Z n) (potentialMap dom w))]
  exact (abs_add_le _ _).trans_lt (by linarith)

end SingleControl.Pulse.Cartesian
