module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.GreenPatch

/-!
# Orientation of the arclength coordinate

Along the arc the derivative of the inverse label on the tangent is one.
The unit normal is the normalized gradient of the defining function.
Together these identities determine the sign of the coordinate Jacobian.
-/

@[expose] public section
namespace LocalizedBoundary.Green
open Set Spatial Filter
open scoped ContDiff Topology

theorem arc_positive {Ω Γ : Set Plane} {c : Chart Ω Γ}
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) {ρ a : Plane → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (ha : ContDiff ℝ ∞ a)
    (hn : gradient ρ (c.ξ y) ≠ 0)
    (he : c.n y = ‖gradient ρ (c.ξ y)‖⁻¹ • gradient ρ (c.ξ y))
    (hi : ∀ᶠ x in 𝓝 (c.ξ y), x ∈ frontier Ω → a x ∈ Ioo (0:ℝ) 5 ∧ c.ξ (a x) = x) :
    0 < (fderiv ℝ (fun z => (ρ z,a z)) (c.ξ y)).det := by
  have hξ := c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)
  have hid : a ∘ c.ξ =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_Ioo.eventually_mem hy,hξ.continuousAt.eventually hi] with t ht' h
    obtain ⟨h₁,h₂⟩ := h (c.wall (c.image ht'))
    exact c.inj h₁ ht' h₂
  have hξ' := (hξ.differentiableAt (by simp)).hasDerivAt
  have da := (ha.differentiable (by simp) (c.ξ y)).hasFDerivAt
  have hh := (da.comp_hasDerivAt y hξ').unique
    ((hasDerivAt_id' y).congr_of_eventuallyEq hid)
  have hor := ht y hy
  rw [he] at hor
  have h₀ := congrArg (fun v : Vec => v 0) hor
  have h₁ := congrArg (fun v : Vec => v 1) hor
  simp [vector] at h₀ h₁
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates,h₀,h₁] at hh
  simp only [smul_eq_mul] at hh
  have hd := (hρ.differentiable (by simp) (c.ξ y)).hasFDerivAt.prodMk da
  change 0 < LinearMap.det (fderiv ℝ (fun z => (ρ z,a z)) (c.ξ y)).toLinearMap
  rw [hd.fderiv,Transit.det_columns]
  apply pos_of_mul_pos_right _ (mul_pos (c.rate_pos y) (inv_pos.mpr (norm_pos_iff.mpr hn))).le
  simp only [Transit.area,ContinuousLinearMap.prod_apply]
  linarith only [hh]

end LocalizedBoundary.Green
