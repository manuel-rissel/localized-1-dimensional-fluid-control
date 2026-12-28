module
public import SingleControl.ConservativeStress

/-! # Pairing a Sobolev potential with the divergence of a spatial test -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
local notation "μ" => volume.restrict Ω

theorem scalar_parts (ho : IsOpen Ω) (u : H¹(region Ω)) (i : Fin 2)
    {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    (∫ x in Ω, planeScalar ho u x * fderiv ℝ q x (axis i)) =
      -(∫ x in Ω, pull ho (∇ u) x i * q x) := by
  let φ : TestFunctionOn 2 (region Ω) :=
    ⟨⟨q ∘ vectorEquiv.symm,hq.comp vectorEquiv.symm.contDiff,
      hk.comp_homeomorph vectorEquiv.symm.toHomeomorph,subset_univ _⟩,test_support hs⟩
  have h := (u.property.hasWeakDerivativeOn_list [i] (by simp)).integral_identity φ.1 φ.2
  simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul] at h
  change (∫ x in region Ω, wkpBaseCoordinateCLM u x * fderiv ℝ φ.1.toFun x (unit i)) =
    -(∫ x in region Ω, u.val (singleDerivIndex 2 i) x * φ.1.toFun x) at h
  rw [← coord_integral ho,← coord_integral ho] at h
  refine Eq.trans (integral_congr_ae ?_) (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [Lp.coeFn_compMeasurePreserving (wkpBaseCoordinateCLM u) (coord_volume ho)]
      with x hx
    change planeScalar ho u x = _ at hx
    rw [hx]
    exact congrArg (_ * ·) (deriv_pull hq x i).symm
  filter_upwards [pull_ae ho (∇ u),(coord_volume ho).quasiMeasurePreserving.ae
    (wkpGradientCLM_apply_ae u)] with x hx hd
  simp only [Function.comp_apply,φ,hx,vectorEquiv.symm_apply_apply]
  rw [hd i]

variable {φ : Plane → Vec} {V : H Ω} {d : Scalar Ω}

theorem vector_parts (ho : IsOpen Ω) (u : H¹(region Ω))
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (hV : ⇑V =ᵐ[μ] φ) (hd : ⇑d =ᵐ[μ] divergence φ) :
    ⟪d,planeScalar ho u⟫_ℝ = -⟪V,pull ho (∇ u)⟫_ℝ := by
  let q (i : Fin 2) (x : Plane) := φ x i
  let a (i : Fin 2) (x : Plane) := planeScalar ho u x * fderiv ℝ (q i) x (axis i)
  let b (i : Fin 2) (x : Plane) := pull ho (∇ u) x i * q i x
  have hq (i : Fin 2) : ContDiff ℝ ∞ (q i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ
  have hl (i : Fin 2) : HasCompactSupport (q i) :=
    hk.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i))
  have hp (i : Fin 2) : (∫ x in Ω, a i x) = -(∫ x in Ω, b i x) :=
    scalar_parts ho u i (hq i) (hl i)
      ((tsupport_comp_subset (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i)) _).trans hs)
  have ha (i : Fin 2) : IntegrableOn (a i) Ω :=
    (Lp.memLp (planeScalar ho u)).integrable_mul
      ((((hq i).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (p := 2) ((hl i).fderiv_apply ℝ (axis i)))
  have hb (i : Fin 2) : IntegrableOn (b i) Ω :=
    ((Lp.memLp (pull ho (∇ u))).eval_piLp i).integrable_mul
      ((hq i).continuous.memLp_of_hasCompactSupport (p := 2) (hl i))
  have he : (∫ x in Ω, a 0 x + a 1 x) = -(∫ x in Ω, b 0 x + b 1 x) := by
    rw [integral_add (ha 0) (ha 1),integral_add (hb 0) (hb 1),hp,hp,neg_add]
  rw [L2.inner_def,L2.inner_def]
  refine (integral_congr_ae ?_).trans (he.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hd] with x hx
    have eq (i : Fin 2) : fderiv ℝ (q i) x (axis i) = fderiv ℝ φ x (axis i) i := by
      let L := EuclideanSpace.proj (𝕜 := ℝ) i
      change fderiv ℝ (L ∘ φ) x (axis i) = _
      rw [fderiv_comp x L.differentiableAt (hφ.differentiable (by simp) x),L.fderiv]
      rfl
    simp only [a,eq,Real.inner_apply,hx,divergence,Fin.sum_univ_two]
    ring
  filter_upwards [hV] with x hx
  simp only [b,q,hx,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  ring

theorem offset_parts (dom : Domain Ω Γ) (u : H¹(region Ω))
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (hV : ⇑V =ᵐ[μ] φ) (hd : ⇑d =ᵐ[μ] divergence φ)
    {p W : Scalar Ω} {c : ℝ}
    (hp : ⇑p =ᵐ[μ] fun x => planeScalar dom.isOpen u x - (1/2:ℝ) * W x - c) :
    ⟪d,p⟫_ℝ = -⟪V,pull dom.isOpen (∇ u)⟫_ℝ - (1/2:ℝ) * ⟪d,W⟫_ℝ := by
  let : IsFiniteMeasure (domainMeasure 2 (region Ω)) :=
    isFiniteMeasure_domainMeasure_of_isBounded (region_bounded dom.bounded)
  let C : H¹(region Ω) := wkpConstant c
  let B := planeScalar dom.isOpen
  have hc : ⇑(B C) =ᵐ[μ] fun _ => c :=
    (Lp.coeFn_compMeasurePreserving (wkpBaseCoordinateCLM C) (coord_volume dom.isOpen)).trans
      ((coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp
        (wkpConstant_base_ae (p := 2) (Ω := region Ω) c))
  have he : p = B (u-C) - (1/2:ℝ) • W := by
    rw [map_sub]
    apply Lp.ext
    filter_upwards [hp,hc,Lp.coeFn_sub (B u - B C) ((1/2:ℝ) • W),
      Lp.coeFn_sub (B u) (B C),Lp.coeFn_smul (1/2:ℝ) W] with x hx hy hz hr ht
    rw [hx,hz,Pi.sub_apply,hr,Pi.sub_apply,hy,ht,Pi.smul_apply,smul_eq_mul,sub_right_comm]
  rw [he,inner_sub_right,real_inner_smul_right,vector_parts dom.isOpen _ hφ hk hs hV hd,
    map_sub,show ∇ C = 0 from wkpGradientCLM_constant _,sub_zero]

end SingleControl.Pressure

