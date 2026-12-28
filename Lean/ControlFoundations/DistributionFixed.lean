module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionMomentsAffine
public import ControlFoundations.DistributionAffine

/-!
# Propagation of the local affine representative

For a connected coordinate neighborhood, use the spatial representation
at each time, then the three fixed moment tests on that same neighborhood.
The conclusion supplies a single intercept and the initial covector for
all times, even if a different representative was chosen at every time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionMoments

open Set MeasureTheory FlowAnalysis TorusFourier
open LocalTorusForcing (toTorus toTorus_continuous toTorus_surjective)
open KillingRigidity (localTests)
open AdjointScalar (scalars)
open DistributionAffine (Plane Local per slope affine)

variable {ω : Set Torus} {O : Set Plane}

theorem fixed (hO : IsOpen O) (hc : IsPreconnected O) (hne : O.Nonempty)
    (hsub : toTorus '' O ⊆ ω) (ψ : ℝ → scalars →ₗ[ℝ] ℝ) (l : ℝ → Plane →ₗ[ℝ] ℝ)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, Local ω (ψ t) (l t))
    (hd : ∀ φ : localTests O, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r => ψ r (per O φ)) 0 (Icc 0 1) t) :
    ∃ c : ℝ, ∀ t ∈ Icc (0:ℝ) 1, l t = l 0 ∧ ∀ φ : localTests O,
      ψ t (per O φ) = ∫ x, (c + slope (l 0) x) * (φ : SchwartzMap Plane ℝ) x := by
  have hex (t : ℝ) : ∃ k : ℝ, ∀ _ : t ∈ Icc (0:ℝ) 1, ∀ φ : localTests O,
      ψ t (per O φ) = ∫ x, (k + slope (l t) x) * (φ : SchwartzMap Plane ℝ) x := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨k,hk⟩ := affine hO hc hne hsub (ha t ht)
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose c hrep using hex
  refine ⟨c 0,?_⟩
  intro t ht
  obtain ⟨hct,hlt⟩ := constant_affine hO hne (fun r φ => ψ r (per O φ)) c l hrep hd t ht
  refine ⟨hlt,fun φ => ?_⟩
  rw [hrep t ht,hct,hlt]

/-- A single connected open subset of the lifted control region suffices
to identify the covector in the adjoint cancellation. -/
theorem fixed_covector (ho : IsOpen ω) (hne : ω.Nonempty)
    (ψ : ℝ → scalars →ₗ[ℝ] ℝ) (l : ℝ → Plane →ₗ[ℝ] ℝ)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, Local ω (ψ t) (l t))
    (hd : ∀ f : scalars, DistributionAffine.scalarSupport f ⊆ ω → ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r => ψ r f) 0 (Icc 0 1) t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : l t = l 0 := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨p,rfl⟩ := toTorus_surjective q
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (ho.preimage toTorus_continuous) p hq
  have hS : toTorus '' Metric.ball p r ⊆ ω := image_subset_iff.mpr hsub
  obtain ⟨_,h⟩ := fixed Metric.isOpen_ball (convex_ball p r).isPreconnected
    ⟨p,Metric.mem_ball_self hr⟩ hS ψ l ha
    (fun φ => hd _ ((DistributionAffine.per_support _ φ).trans hS))
  exact (h t ht).1

end ControlFoundations.DistributionMoments
