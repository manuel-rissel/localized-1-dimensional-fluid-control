module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionLocal

/-!
# Local affine representation of scalar annihilators

The distribution acts on a compactly supported planar test via its
periodization. Testing the local curl identity against φ Jv shows that
its distributional derivative in direction v is the constant −l(Jv).
The zero-gradient theorem on connected open sets then determines one
intercept for all tests. The resulting formula also applies to an
annulus or any connected lift of the local control region.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionAffine

open Set MeasureTheory FlowAnalysis TorusFourier RealSmoothSobolev PhysicalMean
open LocalTorusForcing Periodization GlobalVectorCalculus AdjointScalar
open KillingRigidity (localTests TestFunctional distributionDerivative testDerivative)
open DistributionAffine2D PhysicalStress

variable {O : Set Plane} {ω : Set Torus} {ψ : scalars →ₗ[ℝ] ℝ} {l : Plane →ₗ[ℝ] ℝ}

/-- A scalar test multiplied by the quarter-turn of a constant vector. -/
def testVector (q : scalars) (v : Plane) : SmoothField :=
  ⟨fun p => (q : Plane → ℝ) p • quarterTurn v,
    q.property.1.smul contDiff_const,
    fun p k => congrArg (fun r : ℝ => r • quarterTurn v) (q.property.2 p k)⟩

theorem testVector_support (q : scalars) (v : Plane) :
    tsupport (quotient (testVector q v) (smooth _) (periodic _)) ⊆ scalarSupport q := by
  apply closure_mono
  intro z hz
  obtain ⟨x,rfl⟩ := toTorus_surjective z
  intro he
  apply hz
  have hq : (q : Plane → ℝ) x = 0 := congrArg Prod.fst he
  change (q : Plane → ℝ) x • quarterTurn v = 0
  rw [hq,zero_smul]

theorem testVector_mean (q : scalars) (v : Plane) :
    physicalMean (testVector q v) = AdjointScalar.mean q • quarterTurn v := by
  change (∫ x in cell 1, (q : Plane → ℝ) x • quarterTurn v) = _
  rw [integral_smul_const]
  rfl

theorem testVector_curl (q : scalars) (v x : Plane) :
    (curl (testVector q v) : Plane → ℝ) x = fderiv ℝ (q : Plane → ℝ) x v := by
  let g := (q : Plane → ℝ)
  have hg : DifferentiableAt ℝ g x := q.property.1.differentiable (by simp) x
  change directional (fun p => g p * v.1) (1,0) x -
      directional (fun p => g p * (-v.2)) (0,1) x = fderiv ℝ g x v
  rw [directional_mul hg (differentiableAt_const v.1),
      directional_mul hg (differentiableAt_const (-v.2)),clm_apply_coordinates _ v]
  simp [directional,smul_eq_mul]

theorem per_derivative (φ : localTests O) (v : Plane) :
    per O (testDerivative O v φ) = curl (testVector (per O φ) v) := by
  apply Subtype.ext
  funext x
  rw [testVector_curl,per_apply]
  exact LensLocalForcing.periodizedTest_derivative O φ v x

/-- The sign comes from the definition of the distributional derivative. -/
theorem derivative (hsub : toTorus '' O ⊆ ω) (h : Local ω ψ l) (v : Plane) :
    distributionDerivative v (ψ.comp (per O)) = slope l v • integralFunctional O := by
  apply LinearMap.ext
  intro φ
  have hs := (testVector_support (per O φ) v).trans ((per_support O φ).trans hsub)
  rw [KillingRigidity.distributionDerivative_apply,LinearMap.comp_apply,per_derivative,
    h _ hs,testVector_mean,per_mean,map_smul,LinearMap.smul_apply,slope_apply,
    smul_eq_mul,smul_eq_mul]
  ring

theorem coordinates (a : Plane →ₗ[ℝ] ℝ) (x : Plane) :
    a x = a (1,0) * x.1 + a (0,1) * x.2 := by
  have he : x = x.1 • ((1,0) : Plane) + x.2 • ((0,1) : Plane) := by
    apply Prod.ext <;> simp
  calc
    _ = a (x.1 • ((1,0) : Plane) + x.2 • ((0,1) : Plane)) := congrArg a he
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring

theorem affine_basis (hO : IsOpen O) (hconn : IsPreconnected O) (hne : O.Nonempty)
    (hsub : toTorus '' O ⊆ ω) (h : Local ω ψ l) :
    ∃ c : ℝ, ψ.comp (per O) = c • integralFunctional O +
      slope l (1,0) • xFunctional O + slope l (0,1) • yFunctional O := by
  let T := ψ.comp (per O)
  let R := T + (-slope l (1,0)) • xFunctional O + (-slope l (0,1)) • yFunctional O
  have hz (v : Plane) : distributionDerivative v R = 0 := by
    simp only [R,T,KillingRigidity.distributionDerivative_add,
      KillingRigidity.distributionDerivative_smul,derivative hsub h v,
      distributionDerivative_xFunctional,distributionDerivative_yFunctional,smul_smul]
    rw [coordinates (slope l) v,← add_smul,← add_smul]
    ring_nf
    exact zero_smul _ _
  obtain ⟨c,hc⟩ := (DistributionConnected.gradient_eq_zero_iff_constant
    hO hconn hne R).mp ⟨hz _,hz _⟩
  refine ⟨c,?_⟩
  rw [← hc]
  dsimp only [R,T]
  module

theorem affine (hO : IsOpen O) (hconn : IsPreconnected O) (hne : O.Nonempty)
    (hsub : toTorus '' O ⊆ ω) (h : Local ω ψ l) :
    ∃ c : ℝ, ∀ φ : localTests O,
      ψ (per O φ) = ∫ x, (c + slope l x) * (φ : SchwartzMap Plane ℝ) x := by
  obtain ⟨c,hc⟩ := affine_basis hO hconn hne hsub h
  refine ⟨c,fun φ => ?_⟩
  rw [← LinearMap.comp_apply,hc,affine_functional_apply]
  congr 1
  funext x
  rw [coordinates (slope l) x,add_assoc]

/-- Local tests with zero mass and zero first moments are annihilated. -/
theorem vanishes_of_moments (hO : IsOpen O) (hconn : IsPreconnected O) (hne : O.Nonempty)
    (hsub : toTorus '' O ⊆ ω) (h : Local ω ψ l)
    (φ : localTests O) (hm : integralFunctional O φ = 0)
    (hx : xFunctional O φ = 0) (hy : yFunctional O φ = 0) :
    ψ (per O φ) = 0 := by
  obtain ⟨c,hc⟩ := affine_basis hO hconn hne hsub h
  rw [← LinearMap.comp_apply,hc]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,hm,hx,hy,smul_zero,add_zero]

end ControlFoundations.DistributionAffine
