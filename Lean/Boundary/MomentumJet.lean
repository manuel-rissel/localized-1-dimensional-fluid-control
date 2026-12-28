module

public import Boundary.ForcedEvolution

/-!
# Smooth momentum tests in the velocity space

The compact support of the velocity test in the interior allows the
integration by parts identity against arbitrary smooth fields on the
plane. Applying it to the two coordinate multiples of a scalar function
also gives the zero normal trace.
-/

@[expose] public section
namespace LocalizedBoundary.Spatial
open Set MeasureTheory
open scoped InnerProductSpace

variable {Ω : Set Plane} {φ : Plane → Vec}

private theorem test_pair_integrable {f g : Plane → Vec} (hf : Continuous f)
    (hg : Continuous g) (hk : HasCompactSupport g) :
    Integrable (fun x => ⟪f x,g x⟫_ℝ) := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport g) hk
  intro x hx
  by_contra hy
  exact hx (by change ⟪f x,g x⟫_ℝ = 0; rw [image_eq_zero_of_notMem_tsupport hy,inner_zero_right])

theorem test_parts (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (i : Fin 2) {ψ : Plane → Vec} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    (∫ x in Ω, ⟪ψ x, fderiv ℝ φ x (axis i)⟫_ℝ) =
      -(∫ x in Ω, ⟪fderiv ℝ ψ x (axis i), φ x⟫_ℝ) := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have ha (x : Plane) (hx : x ∉ Ω) : ⟪ψ x, fderiv ℝ φ x (axis i)⟫_ℝ = 0 := by
    have hz : fderiv ℝ φ x (axis i) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (axis i))
        (fun hy => hx (hs (tsupport_fderiv_apply_subset ℝ (axis i) hy)))
    rw [hz,inner_zero_right]
  have hb (x : Plane) (hx : x ∉ Ω) : ⟪fderiv ℝ ψ x (axis i), φ x⟫_ℝ = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun hy => hx (hs hy)),inner_zero_right]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ha,
    setIntegral_eq_integral_of_forall_compl_eq_zero hb]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := axis i) (f := ψ) (g := φ)
    (test_pair_integrable ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      hφ.continuous hk)
    (test_pair_integrable hψ.continuous
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hk.fderiv_apply ℝ _))
    (test_pair_integrable hψ.continuous hφ.continuous hk)
    (fun x _ => hψ.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)

private theorem test_gradient (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hd : ∀ x, divergence φ x = 0)
    (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    (∫ x in Ω, ⟪gradient q x,φ x⟫_ℝ) = 0 := by
  let e (i : Fin 2) : Plane → Vec := fun _ => EuclideanSpace.single i (1 : ℝ)
  let f (i : Fin 2) (x : Plane) := ⟪fderiv ℝ (q • e i) x (axis i),φ x⟫_ℝ
  let g (i : Fin 2) (x : Plane) := ⟪(q • e i) x, fderiv ℝ φ x (axis i)⟫_ℝ
  have he (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (q • e i) := hq.smul contDiff_const
  have hf (i : Fin 2) : IntegrableOn (f i) Ω :=
    (test_pair_integrable (((he i).continuous_fderiv (by simp)).clm_apply continuous_const)
      hφ.continuous hk).integrableOn
  have hg (i : Fin 2) : IntegrableOn (g i) Ω :=
    (test_pair_integrable (he i).continuous
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hk.fderiv_apply ℝ _)).integrableOn
  have hb (i : Fin 2) : (∫ x in Ω, g i x) = -(∫ x in Ω, f i x) :=
    test_parts hφ hk hs i (he i)
  have hdq (i : Fin 2) (x : Plane) :
      fderiv ℝ (q • e i) x (axis i) = fderiv ℝ q x (axis i) • e i x :=
    congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
      ((hq.differentiable (by simp) x).hasFDerivAt.smul_const (e i x)).fderiv
  calc
    _ = ∫ x in Ω, f 0 x + f 1 x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [f, hdq, gradient, inner_add_left]
      simp [e,axis]
    _ = -(∫ x in Ω, g 0 x + g 1 x) := by
      rw [integral_add (hf 0) (hf 1), integral_add (hg 0) (hg 1), hb, hb, ← neg_add, neg_neg]
    _ = 0 := by
      have hz (x : Plane) : g 0 x + g 1 x = 0 := by
        change ⟪q x • e 0 x, fderiv ℝ φ x (axis 0)⟫_ℝ +
          ⟪q x • e 1 x, fderiv ℝ φ x (axis 1)⟫_ℝ = 0
        simp only [e,real_inner_smul_left,EuclideanSpace.inner_single_left,
          map_one,one_mul,← mul_add]
        rw [← Fin.sum_univ_two (fun i => fderiv ℝ φ x (axis i) i),← divergence, hd, mul_zero]
      simp [hz]

/-- Every compactly supported smooth divergence-free velocity test
defines a jet with the prescribed first derivatives. -/
theorem test_jet (_ho : IsOpen Ω) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) (hd : ∀ x, divergence φ x = 0) :
    ∃ v : X Ω, (⇑(val Ω v) =ᵐ[volume.restrict Ω] φ) ∧
      ∀ i : Fin 2, ⇑(v.val i.succ) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ φ x (axis i) := by
  let v : Jet Ω := WithLp.toLp 2 (Fin.cases (ofTest Ω φ hφ.continuous hk)
    (dirTest Ω φ hφ hk))
  have hv : ⇑(v 0) =ᵐ[volume.restrict Ω] φ :=
    (hφ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Ω) hk).coeFn_toLp
  have hD (i : Fin 2) : ⇑(v i.succ) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ φ x (axis i) := by
    change ⇑(Fin.cases (motive := fun _ : Fin 3 => H Ω) (ofTest Ω φ hφ.continuous hk) (dirTest Ω φ hφ hk) i.succ) =ᵐ[_] _
    rw [Fin.cases_succ]
    exact (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (p := 2) (μ := volume.restrict Ω) (hk.fderiv_apply ℝ (axis i))).coeFn_toLp
  refine ⟨⟨v,?_,?_⟩,hv,hD⟩
  · apply (mem_H1_iff Ω v).mpr
    intro ψ hψ _ _ i
    rw [integral_congr_ae ((Filter.EventuallyEq.refl _ ψ).comp₂ (inner ℝ) (hD i)),
      integral_congr_ae ((Filter.EventuallyEq.refl _ (fun x => fderiv ℝ ψ x (axis i))).comp₂
        (inner ℝ) hv)]
    exact test_parts hφ hk hs i hψ
  · apply (mem_solenoidal_iff Ω (v 0)).mpr
    intro q hq _
    rw [integral_congr_ae ((Filter.EventuallyEq.refl _ (gradient q)).comp₂ (inner ℝ) hv)]
    exact test_gradient hφ hk hs hd q hq

end LocalizedBoundary.Spatial
