module

public import Boundary.Regularity

/-!
# The classical equation for a smooth representative

Interior tests identify the two components of the weak gradient with the
ordinary derivatives. A second integration by parts identifies the trace of
the Hessian, first almost everywhere and then everywhere by continuity.
No boundary regularity is needed in this step.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Spatial
open MeasureTheory Set Filter
open scoped InnerProductSpace

variable {Ω : Set Plane}

theorem scalar_eq_of_interior_tests (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {w : Scalar Ω} {v : Plane → ℝ} (hv : Continuous v)
    (h : ∀ (q : Plane → ℝ), ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q →
      tsupport q ⊆ Ω → (∫ x in Ω, q x * w x) = ∫ x in Ω, q x * v x) :
    ⇑w =ᵐ[volume.restrict Ω] v := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt
      hb.isCompact_closure.measure_lt_top).ne
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hv.continuousOn
  have hv₂ : MemLp v 2 (volume.restrict Ω) := by
    apply MemLp.of_bound hv.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using hM x (subset_closure hx)
  have hw : w - hv₂.toLp v = 0 := by
    rw [← Submodule.mem_bot (R := ℝ), ← testSpace_orthogonal_eq_bot ho,
      Submodule.mem_orthogonal]
    intro a ha
    obtain ⟨q,hq,k,hs,he⟩ := (mem_testSpace_iff a).mp ha
    rw [inner_sub_right, sub_eq_zero, L2.inner_def, L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) ((h q hq k hs).trans (integral_congr_ae ?_))
    · filter_upwards [he] with x hx
      rw [Real.inner_apply, hx, mul_comm]
    · filter_upwards [he,hv₂.coeFn_toLp] with x hx hy
      rw [Real.inner_apply, hx, hy, mul_comm]
  rw [sub_eq_zero.mp hw]
  exact hv₂.coeFn_toLp

theorem interior_ibp {q u : Plane → ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : Plane) :
    (∫ x in Ω, q x * fderiv ℝ u x a) = -(∫ x in Ω, fderiv ℝ q x a * u x) := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have ha : ∀ x ∉ Ω, q x * fderiv ℝ u x a = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := q) (fun hy => hx (hs hy)),zero_mul]
  have hb : ∀ x ∉ Ω, fderiv ℝ q x a * u x = 0 := by
    intro x hx
    have hz : fderiv ℝ q x a = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ q y a)
        (fun hy => hx (hs (tsupport_fderiv_apply_subset ℝ a hy)))
    rw [hz,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ha,
    setIntegral_eq_integral_of_forall_compl_eq_zero hb]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := q) (g := u) (v := a)
  · exact (((hq.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hu.continuous).integrable_of_hasCompactSupport (k.fderiv_apply ℝ a).mul_right
  · exact (hq.continuous.mul ((hu.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport k.mul_right
  · exact (hq.continuous.mul hu.continuous).integrable_of_hasCompactSupport k.mul_right
  · exact fun x _ => hq.differentiable (by simp) x
  · exact fun x _ => hu.differentiable (by simp) x

theorem ZeroTraceGradient.classical (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ : Scalar Ω} {G : H Ω} (hg : ZeroTraceGradient ψ G) {u : Plane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (he : ⇑ψ =ᵐ[volume.restrict Ω] u) :
    ⇑G =ᵐ[volume.restrict Ω] gradient u := by
  have hd (j : Fin 2) : ⇑(component Ω j G) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ u x (axis j) := by
    apply scalar_eq_of_interior_tests ho hb
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
    intro q hq k hs
    let e : Plane → Vec := fun _ => EuclideanSpace.single j (1 : ℝ)
    have hh := hg (q • e) (hq.smul contDiff_const) k.smul_right
    have hd (x : Plane) (i : Fin 2) :
        fderiv ℝ (q • e) x (axis i) = fderiv ℝ q x (axis i) • e x :=
      congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
        ((hq.differentiable (by simp) x).hasFDerivAt.smul_const (e x)).fderiv
    have hv (x : Plane) : divergence (q • e) x = fderiv ℝ q x (axis j) := by
      simp [divergence,hd,e]
    rw [interior_ibp hq k hs hu (axis j)]
    refine Eq.trans (integral_congr_ae ?_) (hh.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [component_ae Ω j G] with x hx
      simp [e,real_inner_smul_left,EuclideanSpace.inner_single_left,hx]
    · filter_upwards [he] with x hx
      rw [hv,hx,mul_comm]
  filter_upwards [hd 0,hd 1,component_ae Ω 0 G,component_ae Ω 1 G] with x h₀ h₁ hx hy
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa [axis] using hx.symm.trans h₀
  · simpa [axis] using hy.symm.trans h₁

/-- The trace of the classical Hessian represents the distributional Laplacian. -/
theorem WeakPoisson.classical (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ω ψ : Scalar Ω} {G : H Ω} (hw : WeakPoisson ω ψ G) {u : Plane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (he : ⇑ψ =ᵐ[volume.restrict Ω] u)
    {f : Plane → ℝ} (hf : Continuous f) (hfω : ⇑ω =ᵐ[volume.restrict Ω] f) :
    (⇑G =ᵐ[volume.restrict Ω] gradient u) ∧ ∀ z ∈ Ω,
      fderiv ℝ (fderiv ℝ u) z (1,0) (1,0) + fderiv ℝ (fderiv ℝ u) z (0,1) (0,1) = f z := by
  have hg := hw.graph.zeroTrace.classical ho hb hu he
  refine ⟨hg,?_⟩
  let D := fun a x : Plane => fderiv ℝ u x a
  let H := fun a x : Plane => fderiv ℝ (D a) x a
  have hd (a) : ContDiff ℝ (⊤ : ℕ∞) (D a) :=
    (hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hc (a) : Continuous (H a) :=
    ((hd a).continuous_fderiv (by simp)).clm_apply continuous_const
  have hH (a x : Plane) : H a x = fderiv ℝ (fderiv ℝ u) x a a := by
    dsimp only [H,D]
    rw [fderiv_clm_apply
      ((hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x)
      (differentiableAt_const _)]
    simp
  have hω : ⇑ω =ᵐ[volume.restrict Ω] fun x => H (1,0) x + H (0,1) x := by
    apply scalar_eq_of_interior_tests ho hb ((hc _).add (hc _))
    intro q hq k hs
    have h₁ (a) : IntegrableOn (fun x => q x * H a x) Ω :=
      ((hq.continuous.mul (hc a)).integrable_of_hasCompactSupport k.mul_right).integrableOn
    have h₂ (a) : IntegrableOn (fun x => fderiv ℝ q x a * D a x) Ω :=
      ((((hq.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        (hd a).continuous).integrable_of_hasCompactSupport (k.fderiv_apply ℝ a).mul_right).integrableOn
    change _ = ∫ x in Ω, q x * (H (1,0) x + H (0,1) x)
    have h₃ (a) : (∫ x in Ω, q x * H a x) =
        -(∫ x in Ω, fderiv ℝ q x a * D a x) := interior_ibp hq k hs (hd a) a
    simp only [mul_add]
    rw [integral_add (h₁ _) (h₁ _),h₃,h₃,← neg_add,← integral_add (h₂ _) (h₂ _)]
    have hh := hw.test q hq k hs
    rw [gradTest,inner_ofTest] at hh
    refine (neg_eq_iff_eq_neg.mp hh.symm).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [hg] with x hx
    simp [hx,PiLp.inner_apply,Fin.sum_univ_two,D,mul_comm]
  have hi := Measure.eqOn_open_of_ae_eq (hω.symm.trans hfω) ho
    ((hc _).add (hc _)).continuousOn hf.continuousOn
  intro z hz
  simpa only [hH] using hi hz

end LocalizedBoundary.Spatial
