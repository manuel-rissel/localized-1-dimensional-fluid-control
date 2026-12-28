module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Parametrization
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# The orientation of a conformal boundary coordinate

Project the horizontal boundary curve onto a nondegenerate coordinate to
differentiate the change of variable. The vertical derivative points into
the domain. By the Cauchy–Riemann equations it is the quarter-turn of the
horizontal derivative. Thus the boundary label has positive derivative.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set Spatial Filter
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {F : Plane → Plane} {s : ℝ → ℝ}

theorem conformal_wall (hf : ContDiff ℝ 1 F)
    (hc : ∀ z ∈ upper, fderiv ℝ F z (0,1) = Transit.turn (fderiv ℝ F z (1,0)))
    (a : ℝ) : fderiv ℝ F (a,0) (0,1) = Transit.turn (fderiv ℝ F (a,0) (1,0)) := by
  have hd := hf.continuous_fderiv (by simp)
  have h₁ : Continuous (fun b : ℝ => fderiv ℝ F (a,b) (0,1)) :=
    (hd.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have h₂ : Continuous (fun b : ℝ => Transit.turn (fderiv ℝ F (a,b) (1,0))) := by
    have he : Continuous (fun b : ℝ => fderiv ℝ F (a,b) (1,0)) :=
      (hd.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    exact he.snd.neg.prodMk he.fst
  have he : (fun b : ℝ => fderiv ℝ F (a,b) (0,1)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun b => Transit.turn (fderiv ℝ F (a,b) (1,0))) := by
    filter_upwards [self_mem_nhdsWithin] with b hb using hc (a,b) hb
  exact tendsto_nhds_unique
    ((h₁.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.congr' he)
    (h₂.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

private theorem label_derivative {p q : ℝ → Plane} {v : Plane} {y : ℝ}
    (hp : HasDerivAt p v (s y)) (hv : v ≠ 0) (hs : ContinuousAt s y)
    (hq : DifferentiableAt ℝ q y) (he : p ∘ s =ᶠ[𝓝 y] q) :
    deriv q y = deriv s y • v := by
  obtain ⟨L,hL⟩ : ∃ L : Plane →L[ℝ] ℝ, L v ≠ 0 := by
    by_cases h : v.1 = 0
    · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, fun he => hv (Prod.ext h he)⟩
    · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,h⟩
  have hs' := HasDerivAt.of_comp_left hs (L.hasFDerivAt.comp_hasDerivAt (s y) hp)
    (L.hasFDerivAt.comp_hasDerivAt y hq.hasDerivAt) hL
    (he.mono fun _ hx => congrArg L hx)
  exact (hp.scomp y hs'.differentiableAt.hasDerivAt).congr_of_eventuallyEq he.symm |>.deriv

private theorem inward {a : ℝ} {ρ : Plane → ℝ} (hf : ContDiff ℝ 1 F)
    (hm : MapsTo F upper Ω) (hρ : DifferentiableAt ℝ ρ (F (a,0))) (hz : ρ (F (a,0)) = 0)
    (hw : ∀ᶠ x in 𝓝 (F (a,0)), x ∈ Ω ↔ ρ x < 0) :
    fderiv ℝ ρ (F (a,0)) (fderiv ℝ F (a,0) (0,1)) ≤ 0 := by
  have hd := (hf.differentiable (by simp) (a,0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0:ℝ) a).prodMk (hasDerivAt_id' (0:ℝ)))
  have hd' := hρ.hasFDerivAt.comp_hasDerivAt 0 hd
  apply le_of_tendsto hd'.tendsto_slope_zero_right
  have hc : Tendsto (fun b : ℝ => F (a,b)) (𝓝[>] 0) (𝓝 (F (a,0))) :=
    hd.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,hc.eventually hw] with b hb he
  simp only [Function.comp_apply, zero_add, hz, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hb)) (he.mp (hm hb)).le

theorem wallLabel_pos
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hf : ContDiff ℝ 1 F) (hm : MapsTo F upper Ω)
    (hc : ∀ z ∈ upper, fderiv ℝ F z (0,1) = Transit.turn (fderiv ℝ F z (1,0)))
    (hn : ∀ a : ℝ, fderiv ℝ F (a,0) (1,0) ≠ 0) (hs : Continuous s)
    (hw : ∀ y ∈ Icc (0:ℝ) 5, F (s y,0) = c.ξ y)
    (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) : 0 < deriv s y := by
  have hp : HasDerivAt (fun a => F (a,0)) (fderiv ℝ F (s y,0) (1,0)) (s y) :=
    (hf.differentiable (by simp) (s y,0)).hasFDerivAt.comp_hasDerivAt (f := fun x => (x, (0 : ℝ))) (s y)
      ((hasDerivAt_id' (s y)).prodMk (hasDerivAt_const (s y) (0:ℝ)))
  have hξ := (c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by simp)
  have hder := label_derivative hp (hn (s y)) hs.continuousAt hξ
    ((isOpen_Ioo.eventually_mem hy).mono fun t h => hw t (Ioo_subset_Icc_self h))
  obtain ⟨ρ,hρ,hz,hg,hw',hn'⟩ := c.normal y hy
  have he := hw y (Ioo_subset_Icc_self hy)
  have hi := inward (a := s y) hf hm (hρ.differentiable (by simp) _)
    (by rwa [he]) (by rwa [he])
  rw [he,conformal_wall hf hc] at hi
  have hh : fderiv ℝ ρ (c.ξ y) (Transit.turn (deriv c.ξ y)) < 0 := by
    have hor := ht y hy
    rw [hn'] at hor
    have h₀ := congrArg (fun v : Vec => v 0) hor
    have h₁ := congrArg (fun v : Vec => v 1) hor
    simp [vector,-gradient_zero,-gradient_one] at h₀ h₁
    have heq : fderiv ℝ ρ (c.ξ y) (Transit.turn (deriv c.ξ y)) =
        -(c.rate y * ‖gradient ρ (c.ξ y)‖⁻¹ * Arc.detFactor (gradient ρ (c.ξ y)) (gradient ρ (c.ξ y))) := by
      rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates]
      simp only [Transit.turn,h₀,h₁,Arc.detFactor,gradient_zero,gradient_one,smul_eq_mul]
      ring
    rw [heq]
    exact neg_neg_of_pos (mul_pos (mul_pos (c.rate_pos y) (inv_pos.mpr (norm_pos_iff.mpr hg)))
      (Arc.detFactor_pos hg))
  have hs' (r : ℝ) (v : Plane) : Transit.turn (r • v) = r • Transit.turn v := by
    ext <;> simp [Transit.turn]
  rw [hder, hs', map_smul,smul_eq_mul] at hh
  exact lt_of_not_ge fun h => hh.not_ge (mul_nonneg_of_nonpos_of_nonpos h hi)

theorem wallOrder (_he : c.Embedded)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hf : ContDiff ℝ 1 F) (hm : MapsTo F upper Ω)
    (hc : ∀ z ∈ upper, fderiv ℝ F z (0,1) = Transit.turn (fderiv ℝ F z (1,0)))
    (hn : ∀ a : ℝ, fderiv ℝ F (a,0) (1,0) ≠ 0) (hs : Continuous s)
    (hw : ∀ y ∈ Icc (0:ℝ) 5, F (s y,0) = c.ξ y) : StrictMonoOn s (Icc 0 5) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hs.continuousOn
  rw [interior_Icc]
  exact wallLabel_pos ht hf hm hc hn hs hw

end LocalizedBoundary.HalfPlane
