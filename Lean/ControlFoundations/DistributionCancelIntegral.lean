module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionCancel

/-!
# Integral form of the skew-adjoint calculation

The fixed covector can be paired with K before or after integration.
This gives the scalar distribution representing the transposed coupling
on arbitrary smooth tests, including tests of nonzero mean.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionCancel

open Set MeasureTheory FlowAnalysis RealSmoothSobolev TorusFourier PhysicalPhaseSpace
open PhysicalMean LinearizedVorticityOperator Periodization
open AdjointScalar DistributionSkew DistributionAffine

variable {ω : Set Torus} {ψ : scalars →ₗ[ℝ] ℝ} {l : Plane →ₗ[ℝ] ℝ}

theorem covector_product (b : Plane →ₗ[ℝ] ℝ) (q : scalars) (Y : SmoothField) :
    b (physicalMean (product q Y)) =
      ∫ x in cell 1, (q : Plane → ℝ) x * b ((Y : Plane → Plane) x) := by
  let B := LinearMap.toContinuousLinearMap b
  have hi := continuous_integrable _ (smooth (product q Y)).continuous
  change B (physicalMean (product q Y)) = _
  unfold physicalMean
  rw [← B.integral_comp_comm hi]
  refine setIntegral_congr_fun (isCompact_cell 1).measurableSet (fun x _ => ?_)
  rw [product_apply,map_smul,smul_eq_mul]
  rfl

/-- The coordinate covectors give the two componentwise skew identities. -/
theorem skew_integral (b : Plane →ₗ[ℝ] ℝ) (ζ q : scalars) :
    (∫ x in cell 1, (ζ : Plane → ℝ) x * b ((velocity q : Plane → Plane) x)) =
      -(∫ x in cell 1, (q : Plane → ℝ) x * b ((velocity ζ : Plane → Plane) x)) := by
  rw [← covector_product,← covector_product,DistributionSkew.skew,map_neg]

theorem skew_first (ζ q : scalars) :
    (∫ x in cell 1, (ζ : Plane → ℝ) x * ((velocity q : Plane → Plane) x).1) =
      -(∫ x in cell 1, (q : Plane → ℝ) x * ((velocity ζ : Plane → Plane) x).1) :=
  skew_integral (LinearMap.fst ℝ ℝ ℝ) ζ q

theorem skew_second (ζ q : scalars) :
    (∫ x in cell 1, (ζ : Plane → ℝ) x * ((velocity q : Plane → Plane) x).2) =
      -(∫ x in cell 1, (q : Plane → ℝ) x * ((velocity ζ : Plane → Plane) x).2) :=
  skew_integral (LinearMap.snd ℝ ℝ ℝ) ζ q

theorem nonlinear_moment (ζ : scalars) (b : Plane →ₗ[ℝ] ℝ) :
    (∫ x in cell 1, (ζ : Plane → ℝ) x * b ((velocity ζ : Plane → Plane) x)) = 0 := by
  linarith [skew_integral b ζ ζ]

/-- K*(ζ∇ψ) is represented by the smooth scalar function −ℓ(Kζ).
The first equality is the localization in the support of ζ. -/
theorem kstar_integral (ζ : scalars) (hs : scalarSupport ζ ⊆ ω) (hψ : Local ω ψ l)
    (q : scalars) :
    adjointCoupling ζ ψ q =
      ∫ x in cell 1, (ζ : Plane → ℝ) x * slope l ((velocity q : Plane → Plane) x) := by
  rw [adjointCoupling,gradient_local hψ _ ((support_product _ _).trans hs),covector_product]

theorem kstar_representation (ζ : scalars) (hs : scalarSupport ζ ⊆ ω)
    (hψ : Local ω ψ l) (q : scalars) :
    adjointCoupling ζ ψ q =
      -(∫ x in cell 1, (q : Plane → ℝ) x * slope l ((velocity ζ : Plane → Plane) x)) :=
  (kstar_integral ζ hs hψ q).trans (skew_integral _ _ _)

/-- The distributional equation tested against an arbitrary smooth q. -/
theorem adjoint_equation {T : Set ℝ} {t : ℝ} {Ψ : ℝ → scalars →ₗ[ℝ] ℝ}
    (Y : SmoothField) (hY : Y ∈ solenoidalFields) (hz : physicalMean Y = 0)
    (hs : scalarSupport (curl Y) ⊆ ω) (hψ : Local ω (Ψ t) l) (q : scalars)
    (hd : HasDerivWithinAt (fun r => Ψ r q) (Ψ t (curl (-mixed Y (velocity q)))) T t) :
    HasDerivWithinAt (fun r => Ψ r q)
      (gradient (Ψ t) (product q Y) -
        ∫ x in cell 1, (q : Plane → ℝ) x * slope l ((Y : Plane → Plane) x)) T t := by
  have hv := velocity_unique (curl Y) Y hY hz (fun x => by rw [mean_curl,sub_zero]; rfl)
  rw [transposed_generator Y hY, kstar_representation (curl Y) hs hψ q,← hv,
    ← sub_eq_add_neg] at hd
  exact hd

end ControlFoundations.DistributionCancel
