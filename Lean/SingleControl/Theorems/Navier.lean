module
public import SingleControl.Theorems.NavierFrame

/-! # Lions and Navier boundary laws

The boundary is parametrized by arclength and oriented by Jn. The
additional tangential derivative is required when the normal flow varies.
Only first derivatives at the point of interest enter these identities.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Navier
open LocalizedBoundary.Spatial Filter
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped Topology InnerProductSpace

variable {u : Plane → Plane} {γ : ℝ → Plane} {n : ℝ → Vec} {s κ : ℝ}

/-- Differentiate the actual normal trace along the boundary. -/
theorem normal_trace_derivative (hu : DifferentiableAt ℝ u (γ s))
    (hγ : HasDerivAt γ (vectorEquiv.symm (turn (n s))) s)
    (hc : HasDerivAt n (κ • turn (n s)) s) :
    HasDerivAt (fun t => ⟪vector (u (γ t)),n t⟫_ℝ)
      (κ * ⟪vector (u (γ s)),turn (n s)⟫_ℝ +
        ⟪gradient (fderiv ℝ u (γ s)) (turn (n s)),n s⟫_ℝ) s := by
  have hv := vectorEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    (hu.hasFDerivAt.comp_hasDerivAt s hγ)
  have hd := hv.inner ℝ hc
  rw [real_inner_smul_right] at hd
  exact hd

/-- The inhomogeneous law, with both the curvature term and the
tangential derivative of the prescribed normal velocity. -/
theorem navier_identity (hu : DifferentiableAt ℝ u (γ s))
    (hγ : HasDerivAt γ (vectorEquiv.symm (turn (n s))) s) (hn : ‖n s‖ = 1)
    (hc : HasDerivAt n (κ • turn (n s)) s)
    {Q : ℝ → ℝ} (hQ : Q =ᶠ[𝓝 s] fun t => ⟪vector (u (γ t)), n t⟫_ℝ) :
    2 * ⟪strain (fderiv ℝ u (γ s)) (n s), turn (n s)⟫_ℝ =
      planarCurl u (γ s) - 2 * κ * ⟪vector (u (γ s)),turn (n s)⟫_ℝ + 2 * deriv Q s := by
  rw [hQ.deriv_eq, (normal_trace_derivative hu hγ hc).deriv,
    ← curl_pairing hu hn, strain_pairing]
  ring

/-- Equivalence under impermeability. The curvature convention is
∂τn = κτ, so the coefficient on the Navier side is positive 2κ. -/
theorem lions_iff_navier (hu : DifferentiableAt ℝ u (γ s))
    (hγ : HasDerivAt γ (vectorEquiv.symm (turn (n s))) s) (hn : ‖n s‖ = 1)
    (hc : HasDerivAt n (κ • turn (n s)) s)
    (ht : ∀ᶠ t in 𝓝 s, ⟪vector (u (γ t)), n t⟫_ℝ = 0) :
    planarCurl u (γ s) = 0 ↔
      2 * ⟪strain (fderiv ℝ u (γ s)) (n s),turn (n s)⟫_ℝ +
        2 * κ * ⟪vector (u (γ s)),turn (n s)⟫_ℝ = 0 := by
  rw [navier_identity hu hγ hn hc (Q := fun _ => 0) (ht.mono fun _ h => h.symm),
    deriv_const, mul_zero, add_zero, sub_add_cancel]

end SingleControl.Theorems.Navier
