module
public import SingleControl.Theorems.AngleGrid

/-! # The gain and primitive budget at all sufficiently small angles -/
@[expose] public noncomputable section
namespace SingleControl.Calibration
open Filter Topology Set

/-- The nonlinear error and the exact refund can be made small together,
with the gain and the uniform stability constant already fixed. -/
theorem angle_budget {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (a b κ A₀ C : ℝ) (b₀ : ℝ → ℝ) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ ≤ 1 ∧ A₀*θ ≤ 1 ∧ C*(A₀*θ) < ε/2 ∧
      |angleCost a b κ A₀ b₀ θ| ≤ 1 ∧ 2*angleCost a b κ A₀ b₀ θ < η/2 := by
  have ht : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (angleCost a b κ A₀ b₀) (𝓝[>] 0) (𝓝 0) := Signed.grid_cost a b κ A₀ b₀
  have hA := ht.const_mul A₀
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one),
    hA.eventually (gt_mem_nhds (show A₀*0 < 1 by simp)),
    (hA.const_mul C).eventually (gt_mem_nhds (show C*(A₀*0) < ε/2 by
      rw [mul_zero,mul_zero]; exact half_pos hε)),
    hd.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp)),
    (hd.const_mul 2).eventually (gt_mem_nhds (show 2*(0:ℝ) < η/2 by
      rw [mul_zero]; exact half_pos hη))] with θ hθ h₁ h₂ h₃ h₄ h₅
  exact ⟨hθ,h₁.le,h₂.le,h₃,h₄.le,h₅⟩

end SingleControl.Calibration
