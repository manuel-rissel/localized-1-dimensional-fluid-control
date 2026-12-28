module
public import Boundary.EnergyFlow
public import Boundary.ScalarProduct
public import Boundary.BalanceContraction

/-!
# Cancellation for the transported Dirichlet scalar

Testing the weak gradient of the zero extension against a single
coordinate vector identifies the Dirichlet gradient in Euclidean
coordinates. The scalar transport identity then applies directly, with
integrability supplied by the product field and gradient in L².
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory SobolevSpace
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K : ℝ} {z w : Scalar Ω} {G D : H Ω}

theorem Spatial.DirichletGraph.weak_gradient (hg : DirichletGraph z G) (ho : IsOpen Ω)
    (j : Fin 2) :
    HasWeakDerivativeOn (region Ω) [j] (fun x => z (vectorEquiv.symm x))
      (fun x => G (vectorEquiv.symm x) j) := by
  refine ⟨memLp_locallyIntegrableOn_domain
    ((Lp.memLp z).comp_measurePreserving (inverse_volume ho)) (by norm_num),
    memLp_locallyIntegrableOn_domain ((velocity_memLp ho G).eval_piLp j) (by norm_num),?_⟩
  intro φ _
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ.toFun := φ.contDiff
  let p := φ.toFun ∘ vectorEquiv
  let e : Plane → Vec := fun _ => unit j
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := φ.contDiff.comp vectorEquiv.contDiff
  have hk : HasCompactSupport p := φ.hasCompactSupport.comp_homeomorph vectorEquiv.toHomeomorph
  have he := hg.zeroTrace (p • e) (hp.smul contDiff_const) hk.smul_right
  have hd (x : Plane) (i : Fin 2) :
      fderiv ℝ (p • e) x (axis i) = fderiv ℝ φ.toFun (vectorEquiv x) (unit i) • unit j := by
    have h₀ : fderiv ℝ (p • e) x (axis i) = fderiv ℝ p x (axis i) • unit j :=
      congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
        ((hp.differentiable (by simp) x).hasFDerivAt.smul_const (unit j)).fderiv
    rw [h₀]
    unfold p
    rw [fderiv_comp _ (hφ.differentiable (by simp) _) (vectorEquiv.differentiable _),
      vectorEquiv.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,e_axis]
  have hv (x : Plane) :
      divergence (p • e) x = fderiv ℝ φ.toFun (vectorEquiv x) (unit j) := by
    simp [divergence,hd,unit]
  simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul]
  change (∫ x in region Ω, z (vectorEquiv.symm x) * fderiv ℝ φ.toFun x (unit j)) =
    -(∫ x in region Ω, G (vectorEquiv.symm x) j * φ.toFun x)
  rw [← coord_integral ho,← coord_integral ho]
  simp only [vectorEquiv.symm_apply_apply]
  rw [← add_eq_zero_iff_eq_neg,add_comm,add_eq_zero_iff_eq_neg]
  simp only [hv] at he
  simpa [p,e,unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm] using he

private theorem cancel_product (h : Domain Ω Γ) (u : X Ω) (hg : DirichletGraph z G)
    {A : H Ω} (ha : ∀ᵐ x ∂volume.restrict Ω, A x = z x • val Ω u x) :
    ⟪G,A⟫_ℝ = 0 := by
  have he : (fun x => ⟪A (vectorEquiv.symm x),G (vectorEquiv.symm x)⟫_ℝ)
      =ᵐ[volume.restrict (region Ω)] fun x =>
        z (vectorEquiv.symm x) * ⟪val Ω u (vectorEquiv.symm x),G (vectorEquiv.symm x)⟫_ℝ := by
    filter_upwards [(inverse_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp ha] with x hx
    simp only [Function.comp_apply] at hx
    rw [hx,real_inner_smul_left]
  have hi := (inverse_volume h.isOpen).integrable_comp_of_integrable
    (L2.integrable_inner (𝕜 := ℝ) A G)
  rw [real_inner_comm,L2.inner_def,← (inverse_volume h.isOpen).integral_comp
    vectorEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  exact (integral_congr_ae he).trans (h.scalar_skew u _ _
    ((Lp.memLp z).comp_measurePreserving (inverse_volume h.isOpen))
    (velocity_memLp h.isOpen G) (hg.weak_gradient h.isOpen) (hi.congr he))

theorem Domain.advect_cancel (h : Domain Ω Γ) (u : X Ω) (hg : DirichletGraph z G) :
    ⟪G,advect u z⟫_ℝ = 0 := by
  obtain ⟨_,⟨l⟩⟩ := h.velocity_interpolation
  exact cancel_product h u hg (advect_ae l u hg)

theorem advect_sub (l : VelocityInterpolation Ω K) (u v : X Ω)
    (hg : DirichletGraph z G) (hw : DirichletGraph w D) :
    advect u z - advect v w = advect u (z-w) + advect (u-v) w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (advect u z) (advect v w),
    Lp.coeFn_add (advect u (z-w)) (advect (u-v) w),advect_ae l u hg,advect_ae l v hw,
    advect_ae l u (hg.sub hw),advect_ae l (u-v) hw,Lp.coeFn_sub z w,
    Lp.coeFn_sub (val Ω u) (val Ω v)] with x hs ha hu hv h₁ h₂ hz hd
  rw [hs,Pi.sub_apply,ha,Pi.add_apply,hu,hv,h₁,h₂,hz,Pi.sub_apply,map_sub,hd,Pi.sub_apply,
    sub_smul,smul_sub]
  abel

end LocalizedBoundary
