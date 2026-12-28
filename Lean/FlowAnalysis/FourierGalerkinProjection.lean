module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinForms

@[expose] public section

/-!
# Fourier meaning and consistency of the Galerkin projection

On real solenoidal fields the actual L2 orthogonal projection is exactly the
symmetric Fourier cutoff. It therefore converges in every available Sobolev
order and retains the spatial mean. The physical Stokes operator preserves
each Galerkin space, so testing the Galerkin equation by Au is legitimate.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinProjection

open Set Filter FourierLeray TorusFourier TorusSobolev TorusReal
open RealSmoothSobolev RealSobolevDensity FourierGalerkinSpace FourierGalerkinForms
open PhysicalDriftLipschitz PhysicalTranslatedControl ViscousProfiles TorusLaplacian
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

def truncateState (S : Finset Frequency) (u : TorusL2) (hr : IsReal u)
    (hp : leray u = u) : Space S :=
  ⟨truncateL2 (symmetricSet S) u, symmetric_truncate_isReal S u hr,
    truncate_leray_fixed _ u hp, fun k hk => by
      rw [truncateL2_fourier, ite_eq_right hk]⟩

theorem residual_inner_zero (S : Finset Frequency) (u : TorusL2) (v : Space S) :
    inner ℂ (u - truncateL2 (symmetricSet S) u) v.val = 0 := by
  classical
  rw [← fourier.inner_map_map, lp.inner_eq_tsum]
  refine (tsum_congr (fun k => ?_)).trans (tsum_zero : (∑' _ : Frequency, (0 : ℂ)) = 0)
  simp only [map_sub, lp.coeFn_sub, Pi.sub_apply]
  by_cases hk : k ∈ symmetricSet S
  · rw [truncateL2_fourier, ite_eq_left hk, sub_self, inner_zero_left]
  · rw [coefficient_zero S v k hk, inner_zero_right]

/-- The Hilbert projection is the actual integral Fourier truncation on the
real solenoidal phase space, rather than only an abstract finite-rank map. -/
theorem project_eq_truncateState (S : Finset Frequency) (u : TorusL2)
    (hr : IsReal u) (hp : leray u = u) : project S u = truncateState S u hr hp := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_project]
  change inner ℝ u v.val = inner ℝ (truncateL2 (symmetricSet S) u) v.val
  rw [real_inner_eq_complex_re, real_inner_eq_complex_re]
  have h := congrArg Complex.re (residual_inner_zero S u v)
  rw [inner_sub_left, Complex.sub_re, Complex.zero_re] at h
  exact sub_eq_zero.mp h

theorem project_underlying (S : Finset Frequency) (u : TorusL2)
    (hr : IsReal u) (hp : leray u = u) :
    (project S u).val = truncateL2 (symmetricSet S) u := by
  rw [project_eq_truncateState S u hr hp]
  rfl

theorem realize_project (S : Finset Frequency) (m : ℕ) (u : TorusL2)
    (hr : IsReal u) (hp : leray u = u) :
    realize m (field S (project S u)) = truncate (m : ℝ) (symmetricSet S) u := by
  apply Subtype.ext
  rw [field_underlying, project_underlying S u hr hp]
  rfl

/-- Strong Galerkin approximation uses the true Sobolev norm of the initial
field at every available integer order. -/
theorem project_tendsto (m : ℕ) (u : Sobolev (m : ℝ))
    (hr : IsReal u.val) (hp : leray u.val = u.val) :
    Tendsto (fun S => realize m (field S (project S u.val))) atTop (𝓝 u) := by
  simpa only [realize_project _ m _ hr hp, Function.comp_def] using
    (truncate_tendsto (m : ℝ) u).comp symmetricSet_tendsto

theorem project_preserves_mean (S : Finset Frequency) (u : TorusL2)
    (hr : IsReal u) (hp : leray u = u) : mean (project S u).val = mean u := by
  rw [project_underlying S u hr hp]
  exact symmetric_truncate_mean S u

theorem stokes_fourier (S : Finset Frequency) (u : Space S) (k : Frequency) :
    fourier (stokes 0 (field S u)).val k = stokesSymbol k • fourier u.val k := by
  change fourier (viscousSobolev 0 (field S u) (smooth _) (periodic _)).val k = _
  rw [viscousSobolev_eq_smooth, SmoothSobolev.ofSmoothVector_underlying,
    negativeLaplacianSmooth_fourier]
  have hu : TorusSmooth.vectorL2 (SobolevLens.ofPeriodicPlanar (field S u)
      (smooth _) (periodic _)) = u.val := field_underlying S u 0
  rw [hu]

/-- The finite space contains the genuine physical negative Laplacian. -/
theorem stokes_mem (S : Finset Frequency) (u : Space S) :
    (stokes 0 (field S u)).val ∈ subspace S := by
  refine ⟨RealSobolevReality.realize_isReal 0 (laplacianField (field S u)), ?_, ?_⟩
  · exact congrArg Subtype.val (projection_viscousSobolev 0 (field S u)
      (smooth _) (periodic _) (field_divergence S u))
  · intro k hk
    rw [stokes_fourier, coefficient_zero S u k hk, smul_zero]

theorem stokesVector_underlying (S : Finset Frequency) (u : Space S) :
    (stokesVector S u).val = (stokes 0 (field S u)).val := by
  exact congrArg Subtype.val (project_coe S ⟨(stokes 0 (field S u)).val, stokes_mem S u⟩)

theorem field_stokesVector (S : Finset Frequency) (u : Space S) :
    field S (stokesVector S u) = laplacianField (field S u) := by
  apply realize_injective 0
  apply Subtype.ext
  rw [field_underlying, stokesVector_underlying]
  rfl

end FlowAnalysis.FourierGalerkinProjection
