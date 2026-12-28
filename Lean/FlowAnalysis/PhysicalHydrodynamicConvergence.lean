module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalHydrodynamicRemainder
public import FlowAnalysis.IntervalHydrodynamicLimit

@[expose] public section

/-!
# Hydrodynamic convergence for remainders extracted from actual references

Every nonlinear remainder is defined from an actual physical forced solution.
Its temporal derivative, nonlinear equation and initial data are derived
from that solution and the independently specified auxiliary-force identity.
The fixed reference, background and source high bounds follow by compactness.
The interval energy theorem derives the unknown remainder's high bound.

No independently chosen remainder, unknown high bound, residual equation,
or singular-limit conclusion is a premise. Standard existence of the actual
reference family remains explicit. The only fixed background bound supplied
is its spatial derivative bound on the compact return interval; concrete
return constructions supply that bound separately.
-/

noncomputable section

namespace FlowAnalysis.PhysicalHydrodynamicConvergence

open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress PhysicalScaling CoreTransportSobolev
open PhysicalForcedReference PhysicalHydrodynamicRemainder PhysicalQuadratic
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- Compact-time bounds of a prescribed actual physical curve follow from
its genuine Sobolev differentiability; no evolving parameter family occurs. -/
theorem exists_realize_bound (n : ℕ) (v : ℝ → SmoothField)
    (vdot : ℝ → Sobolev (n : ℝ))
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => realize n (v r)) (vdot t) t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖realize n (v t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
  exact ⟨max 0 M, le_max_left _ _, fun t ht => (hM t ht).trans (le_max_right _ _)⟩

/-- Actual forced-reference remainders converge to the specified genuine
linearized solution. All high bounds for the unknown family are derived
internally, and all divergence assertions are restricted to their interval. -/
theorem remainder_tendstoUniformlyOn {ν : ℝ} (m : ℕ) (hm : 2 ≤ m) (hν : 0 ≤ ν)
    (U v : ℝ → SmoothField)
    (Udot vdot g : (n : ℕ) → ℝ → Sobolev (n : ℝ))
    (refs : (δ : ℝ) → Reference ν δ)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U t : Plane → Plane) p = 0)
    (hvd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hUt : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun r => realize n (U r)) (Udot n t) t)
    (hvt : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun r => realize n (v r)) (vdot n t) t)
    (hUzero : U 0 = 0)
    (hstart : ∀ δ > 0, (refs δ).state 0 = v 0)
    (hforce : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      projection (n : ℝ) (realize n (field (refs δ).force (δ * t))) =
        scaledAuxiliaryForce n (U t) (smooth _) (periodic _)
          (Udot n t) (g n t) δ ν)
    (hlinear : ∀ n t, t ∈ Ico (0 : ℝ) 1 →
      vdot n t + projectedMixed n (U t) (v t)
        (smooth _) (smooth _) (periodic _) (periodic _) = g n t)
    (hsource : ∀ n, ContinuousOn (g n) (Icc (0 : ℝ) 1))
    (hbackground : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ico (0 : ℝ) 1,
      PhysicalEnergy.derivativeBound (U t) ≤ D) :
    TendstoUniformlyOn
      (fun δ t => realize m (remainder U (refs δ).state δ t))
      (fun t => realize m (v t)) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  obtain ⟨D, hD, hDbd⟩ := hbackground
  obtain ⟨DHigh, hDHigh, hUbd⟩ := exists_realize_bound (2 * m + 3) U
    (Udot (2 * m + 3)) (hUt (2 * m + 3))
  obtain ⟨V, hV, hvbd⟩ := exists_realize_bound (2 * m) v
    (vdot (2 * m)) (hvt (2 * m))
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn (hsource (2 * m))
  apply IntervalHydrodynamicLimit.hydrodynamic_uniform_convergence_of_equations m hm
    (fun t => (U t : Plane → Plane)) (fun t => (v t : Plane → Plane))
    (fun δ t => (remainder U (refs δ).state δ t : Plane → Plane))
    (fun t => smooth _) (fun δ t => smooth _) (fun t => smooth _)
    (fun t => periodic _) (fun δ t => periodic _) (fun t => periodic _)
    hUd (fun δ hδ t ht => reference_remainder_divergence (refs δ) U hδ.le hUd t ht)
    hvd
    (fun δ => referenceDerivative (refs δ) m (Udot m)) (vdot m) (g m)
    (fun δ => referenceDerivative (refs δ) (2 * m) (Udot (2 * m))) (g (2 * m))
    hD hDHigh (norm_nonneg (realize (2 * m) (v 0))) hV hν hDbd
    (fun t ht => hUbd t ⟨ht.1, ht.2.le⟩)
  · intro δ hδ t ht
    exact reference_remainder_hasDerivAt (refs δ) m U (Udot m) hδ.le t ht (hUt m t ht)
  · intro δ hδ t ht
    exact reference_remainder_hasDerivAt (refs δ) (2 * m) U (Udot (2 * m))
      hδ.le t ht (hUt (2 * m) t ht)
  · exact hvt m
  · intro δ hδ
    change realize m (remainder U (refs δ).state δ 0) = realize m (v 0)
    rw [remainder_initial U (refs δ).state δ hUzero, hstart δ hδ]
  · intro δ hδ
    change ‖realize (2 * m) (remainder U (refs δ).state δ 0)‖ ≤ _
    rw [remainder_initial U (refs δ).state δ hUzero, hstart δ hδ]
  · intro δ hδ t ht
    exact reference_perturbationResidual_eq_zero (refs δ) m U (Udot m) (g m) hδ t
      ⟨ht.1, ht.2.le⟩ (hUt m t ⟨ht.1, ht.2.le⟩)
      (hforce m δ hδ t ⟨ht.1, ht.2.le⟩)
  · intro δ hδ t ht
    exact reference_remainder_equation (refs δ) (2 * m) U (Udot (2 * m)) (g (2 * m))
      hδ t ⟨ht.1, ht.2.le⟩ (hUt (2 * m) t ⟨ht.1, ht.2.le⟩)
      (hforce (2 * m) δ hδ t ⟨ht.1, ht.2.le⟩)
  · exact hlinear m
  · intro t ht
    exact hF t ⟨ht.1, ht.2.le⟩
  · exact hvbd

/-- If the return background also vanishes at time one, the actual physical
controlled endpoint at time delta converges to the linearized target. -/
theorem endpoint_tendsto {ν : ℝ} (m : ℕ) (hm : 2 ≤ m) (hν : 0 ≤ ν)
    (U v : ℝ → SmoothField)
    (Udot vdot g : (n : ℕ) → ℝ → Sobolev (n : ℝ))
    (refs : (δ : ℝ) → Reference ν δ)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U t : Plane → Plane) p = 0)
    (hvd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hUt : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun r => realize n (U r)) (Udot n t) t)
    (hvt : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun r => realize n (v r)) (vdot n t) t)
    (hUzero : U 0 = 0) (hUone : U 1 = 0)
    (hstart : ∀ δ > 0, (refs δ).state 0 = v 0)
    (hforce : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      projection (n : ℝ) (realize n (field (refs δ).force (δ * t))) =
        scaledAuxiliaryForce n (U t) (smooth _) (periodic _)
          (Udot n t) (g n t) δ ν)
    (hlinear : ∀ n t, t ∈ Ico (0 : ℝ) 1 →
      vdot n t + projectedMixed n (U t) (v t)
        (smooth _) (smooth _) (periodic _) (periodic _) = g n t)
    (hsource : ∀ n, ContinuousOn (g n) (Icc (0 : ℝ) 1))
    (hbackground : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ico (0 : ℝ) 1,
      PhysicalEnergy.derivativeBound (U t) ≤ D) :
    Tendsto (fun δ => realize m ((refs δ).state δ)) (𝓝[>] 0)
      (𝓝 (realize m (v 1))) := by
  have h := (remainder_tendstoUniformlyOn m hm hν U v Udot vdot g refs hUd hvd
    hUt hvt hUzero hstart hforce hlinear hsource hbackground).tendsto_at
      (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  simpa only [remainder_terminal U _ _ hUone] using h

end FlowAnalysis.PhysicalHydrodynamicConvergence
