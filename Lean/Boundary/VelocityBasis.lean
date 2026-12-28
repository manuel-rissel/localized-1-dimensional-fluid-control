module

public import Boundary.Hodge
public import Boundary.SpectralProjection

/-!
# Galerkin approximation for finite-energy data

Orthogonality to all rotated test gradients is the distributional
curl-free condition already used in the proof of uniqueness. The same
potential argument therefore applies before any derivatives of the
velocity are available. This proves completeness for the initial data
and identifies a single family of projections in both norms.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Spatial Set Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {Ω Γ : Set Plane}

theorem Spatial.rotated_test (u : H Ω)
    (hu : ∀ v : TestSpace Ω, ⟪u,turnField Ω (testGrad Ω v)⟫_ℝ = 0)
    (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q)
    (hs : tsupport q ⊆ Ω) :
    (∫ x in Ω, u x 1 * gradient q x 0) = ∫ x in Ω, u x 0 * gradient q x 1 := by
  have h2 : MemLp q 2 (volume.restrict Ω) := hq.continuous.memLp_of_hasCompactSupport k
  have hr : Represents (h2.toLp q) q := ⟨hq, k, hs, h2.coeFn_toLp.symm⟩
  let v : TestSpace Ω := ⟨h2.toLp q, q, hr⟩
  have he : representative Ω v = q := (representative_represents v).unique hr
  have hv : ⇑(testGrad Ω v) =ᵐ[volume.restrict Ω] gradient q :=
    (gradTest_ae Ω _ (representative_represents v).1
      (representative_represents v).2.1).trans (congrArg gradient he).eventuallyEq
  have hi (i j : Fin 2) : Integrable (fun x => u x i * gradient q x j) (volume.restrict Ω) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (component Ω j (testGrad Ω v)) (component Ω i u)).congr
    filter_upwards [component_ae Ω j (testGrad Ω v),component_ae Ω i u,hv] with x hx hy hz
    rw [Real.inner_apply,hx,hy,hz,mul_comm]
  rw [← sub_eq_zero,← integral_sub (hi 1 0) (hi 0 1),← hu v,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [turnField_ae (testGrad Ω v),hv] with x hx hy
  rw [hx,hy]
  simp [PiLp.inner_apply,Fin.sum_univ_two]
  ring

theorem Domain.weakPotential (h : Domain Ω Γ) : WeakPotential Ω := by
  intro u hu
  apply h.gradients_of_closed
  intro i j q hq k hs
  have he := rotated_test u hu (q ∘ vectorEquiv) (hq.comp vectorEquiv.contDiff)
    (k.comp_homeomorph vectorEquiv.toHomeomorph) (support_test hs)
  simp only [pull_grad hq] at he
  rw [← coord_integral h.isOpen,← coord_integral h.isOpen]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  fin_cases i <;> fin_cases j
  · rfl
  · exact he
  · exact he.symm
  · rfl

/-- Even an L² initial velocity has convergent finite velocity projections. -/
theorem Domain.velocity_converges (h : Domain Ω Γ) (m : DirichletModes Ω)
    (u : Solenoidal Ω) :
    Tendsto (fun s => m.velocityProjection s u.val) atTop (𝓝 u.val) := by
  have hs := (m.velocityBasis h.isOpen h.bounded h.weakPotential).hasSum_repr u
  simp only [HilbertBasis.repr_apply_apply,m.velocityBasis_eq] at hs
  have ht := hs.map (Solenoidal Ω).subtypeL (Solenoidal Ω).subtypeL.continuous
  simp only [Function.comp_def,map_smul] at ht
  simp only [m.velocityProjection_apply]
  exact ht

end LocalizedBoundary
