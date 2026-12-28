module

public import Boundary.Stream
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# From the variational equation to the Laplacian

Testing the first derivatives of an H¹ field against the two coordinate
multiples of the same function recovers its divergence. Density then turns
the variational equation into an almost everywhere identity. For compactly
supported scalar tests, the zero trace follows from integration by parts
on the whole plane.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace LocalizedBoundary.Spatial

variable {Ω : Set Plane}

/-- The trace of the derivative of G equals the given source in L². -/
theorem laplacian_ae (ho : IsOpen Ω) (G : H1 Ω) (ω : Scalar Ω)
    (h : ∀ (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q),
      tsupport q ⊆ Ω → ⟪gradTest Ω q hq k, G.val 0⟫_ℝ = -(∫ x in Ω, q x * ω x)) :
    ∀ᵐ x ∂volume.restrict Ω, G.val 1 x 0 + G.val 2 x 1 = ω x := by
  have heq : component Ω 0 (G.val 1) + component Ω 1 (G.val 2) - ω = 0 := by
    rw [← Submodule.mem_bot (R := ℝ), ← testSpace_orthogonal_eq_bot ho,
      Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨q, hq, hk, hs, he⟩ := (mem_testSpace_iff w).mp hw
    let e (i : Fin 2) : Plane → Vec := fun _ => EuclideanSpace.single i (1 : ℝ)
    let D (i : Fin 2) := dirTest Ω (q • e i) (hq.smul contDiff_const) hk.smul_right i
    have hx (i : Fin 2) :
        ⟪w, component Ω i (G.val i.succ)⟫_ℝ = -⟪D i, G.val 0⟫_ℝ := by
      have hv := G.property (q • e i) (hq.smul contDiff_const) hk.smul_right
        ((tsupport_smul_subset_left q (e i)).trans hs) i
      rw [inner_ofTest, add_eq_zero_iff_eq_neg] at hv
      rw [L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) hv
      filter_upwards [component_ae Ω i (G.val i.succ), he] with x hx hx'
      simp [e, real_inner_smul_left, EuclideanSpace.inner_single_left, hx, hx', mul_comm]
    have hd (i : Fin 2) : ∀ᵐ x ∂volume.restrict Ω,
        D i x = fderiv ℝ q x (axis i) • e i x := by
      have ha : ⇑(D i) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ (q • e i) x (axis i) :=
        (((hq.smul (contDiff_const (c := (EuclideanSpace.single i (1 : ℝ) : Vec)))).continuous_fderiv
          (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (p := 2) (μ := volume.restrict Ω)
          ((hk.smul_right (f' := e i)).fderiv_apply ℝ (axis i)) |>.coeFn_toLp
      filter_upwards [ha] with x hx'
      exact hx'.trans (congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
        ((hq.differentiable (by simp) x).hasFDerivAt.smul_const (e i x)).fderiv)
    have hD : D 0 + D 1 = gradTest Ω q hq hk := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (D 0) (D 1), hd 0, hd 1,
        ((continuous_gradient hq).memLp_of_hasCompactSupport
          (p := 2) (μ := volume.restrict Ω) (compact_gradient hk)).coeFn_toLp]
        with x hx' h₀ h₁ h₂
      rw [hx', Pi.add_apply, h₀, h₁]
      exact h₂.symm
    have hwω : ⟪w, ω⟫_ℝ = ∫ x in Ω, q x * ω x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [he] with x hx'
      simp [hx', mul_comm]
    have hgrad := h q hq hk hs
    rw [← hD, inner_add_left] at hgrad
    rw [inner_sub_right, inner_add_right, hwω, sub_eq_zero]
    exact (congrArg₂ (· + ·) (hx 0) (hx 1)).trans (by
      rw [← neg_add, hgrad, neg_neg])
  have hsum := Lp.coeFn_add (component Ω 0 (G.val 1)) (component Ω 1 (G.val 2))
  rw [sub_eq_zero.mp heq] at hsum
  filter_upwards [hsum, component_ae Ω 0 (G.val 1), component_ae Ω 1 (G.val 2)]
    with x hx h₀ h₁
  rw [hx, Pi.add_apply, h₀, h₁]

/-- A compactly supported scalar test has its ordinary gradient as the
weak gradient of its zero extension. The vector test can meet the boundary. -/
theorem gradient_zeroTrace (q : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) q)
    (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω) (u : Scalar Ω)
    (hu : q =ᵐ[volume.restrict Ω] ⇑u) : ZeroTraceGradient u (gradTest Ω q h k) := by
  intro φ hφ _
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let v (i : Fin 2) := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ)
  let f (i : Fin 2) := v i ∘ φ
  have hf (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (f i) := (v i).contDiff.comp hφ
  let a (i : Fin 2) := fun x => f i x * fderiv ℝ q x (axis i)
  let b (i : Fin 2) := fun x => fderiv ℝ (f i) x (axis i) * q x
  have ha (i : Fin 2) : Integrable (a i) := by
    exact ((hf i).continuous.mul
      ((h.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((k.fderiv_apply ℝ (axis i)).mul_left (f := f i))
  have hb (i : Fin 2) : Integrable (b i) := by
    exact ((((hf i).continuous_fderiv (by simp)).clm_apply
      continuous_const).mul h.continuous).integrable_of_hasCompactSupport
        (k.mul_left (f := fun x => fderiv ℝ (f i) x (axis i)))
  have hab (i : Fin 2) : (∫ x in Ω, a i x) = -(∫ x in Ω, b i x) := by
    have ha' : ∀ x ∉ Ω, a i x = 0 := by
      intro x hx
      have hz : fderiv ℝ q x (axis i) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ q y (axis i))
          (fun hy => hx (hs (tsupport_fderiv_apply_subset ℝ (axis i) hy)))
      simp [a, hz]
    have hb' : ∀ x ∉ Ω, b i x = 0 := by
      intro x hx
      have hz : q x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy))
      simp [b, hz]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero ha',
      setIntegral_eq_integral_of_forall_compl_eq_zero hb']
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := f i) (g := q) (v := axis i) (hb i) (ha i)
      (((hf i).continuous.mul h.continuous).integrable_of_hasCompactSupport
        (k.mul_left (f := f i)))
      (fun x _ => (hf i).differentiable (by simp) x)
      (fun x _ => h.differentiable (by simp) x)
  have hd (i : Fin 2) (x : Plane) :
      fderiv ℝ (f i) x (axis i) = fderiv ℝ φ x (axis i) i :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L (axis i))
      ((v i).hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  calc
    _ = ∫ x in Ω, a 0 x + a 1 x := by
      apply integral_congr_ae
      filter_upwards [((continuous_gradient h).memLp_of_hasCompactSupport
        (p := 2) (μ := volume.restrict Ω) (compact_gradient k)).coeFn_toLp] with x hx
      change gradTest Ω q h k x = gradient q x at hx
      simp [hx, PiLp.inner_apply, Fin.sum_univ_two, a, f, v, axis, mul_comm]
    _ = -(∫ x in Ω, b 0 x + b 1 x) := by
      rw [integral_add (ha 0).integrableOn (ha 1).integrableOn,
        integral_add (hb 0).integrableOn (hb 1).integrableOn, hab, hab, neg_add]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      simp only [b, hd, hx, divergence, Fin.sum_univ_two, mul_add, mul_comm]

/-- The identity for the two zero extensions passes to the strong L² limit. -/
theorem ZeroTraceGradient.limit {q : ℕ → Scalar Ω} {D : ℕ → H Ω} {ψ : Scalar Ω} {G : H Ω}
    (hq : Tendsto q atTop (𝓝 ψ)) (hD : Tendsto D atTop (𝓝 G))
    (h : ∀ n, ZeroTraceGradient (q n) (D n)) : ZeroTraceGradient ψ G := by
  intro φ hφ k
  let v (i : Fin 2) := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ)
  have hc : Continuous (divergence φ) :=
    continuous_finsetSum _ fun i _ => (v i).continuous.comp
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hk : HasCompactSupport (divergence φ) := by
    unfold divergence
    simp only [Fin.sum_univ_two]
    exact ((k.fderiv_apply ℝ (axis 0)).comp_left (map_zero (v 0))).add
      ((k.fderiv_apply ℝ (axis 1)).comp_left (map_zero (v 1)))
  have hd : MemLp (divergence φ) 2 (volume.restrict Ω) :=
    hc.memLp_of_hasCompactSupport hk
  let d : Scalar Ω := hd.toLp _
  have he (u : Scalar Ω) : ⟪d, u⟫_ℝ = ∫ x in Ω, u x * divergence φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    change d x = _ at hx
    rw [hx, Real.inner_apply, mul_comm]
  rw [← inner_ofTest Ω φ hφ.continuous k, ← he ψ]
  apply tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds (x := ofTest Ω φ hφ.continuous k)).inner (𝕜 := ℝ) hD)
    ((tendsto_const_nhds (x := d)).inner (𝕜 := ℝ) hq).neg
  filter_upwards with n
  rw [inner_ofTest, he, h n φ hφ k]

end LocalizedBoundary.Spatial
