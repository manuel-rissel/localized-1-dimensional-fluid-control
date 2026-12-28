module
public import Boundary.TubeProfile
public import Boundary.TubeCalculus
public import Boundary.SmoothCutoff
public import Boundary.WeakLaplacian
public import Boundary.Balance

/-!
# Testing the spatial part of the comparison function

Pair the divergence of the drift with the product of the comparison
function and an interior test. For the second-order term the zero
extension of that test allows integration by parts against the smooth
gradient. Neither calculation requires the drift to be tangent.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {Q L : Scalar Ω} {G : H Ω} {f : Plane → ℝ}

private theorem smooth_drift_test {D : Scalar Ω →L[ℝ] H Ω} (hd : DriftMultiplier D)
    (hf : ContDiff ℝ ∞ f) (hQ : ∀ᵐ x ∂volume.restrict Ω, Q x = f x)
    (hG : ∀ᵐ x ∂volume.restrict Ω, G x = gradient f x) (q : TestSpace Ω) :
    ⟪testGrad Ω q,D Q⟫_ℝ = -⟪G,D q.val⟫_ℝ := by
  obtain ⟨U,hU,hdiv⟩ := hd
  let p := representative Ω q
  have hr : Represents q.val p := representative_represents q
  obtain ⟨hp,k,hs,he⟩ := hr
  have hk : HasCompactSupport (p*f) := k.mul_right
  have ht : tsupport (p*f) ⊆ Ω := tsupport_mul_subset_left.trans hs
  rw [← add_eq_zero_iff_eq_neg,← hdiv (p*f) (hp.mul hf) hk ht]
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_add
    (L2.integrable_inner (𝕜 := ℝ) (testGrad Ω q) (D Q)) (L2.integrable_inner (𝕜 := ℝ) G (D q.val))]
  have hq : ⇑(testGrad Ω q) =ᵐ[volume.restrict Ω] gradient p := gradTest_ae Ω _ hp k
  apply integral_congr_ae
  filter_upwards [hq,hU Q,hU q.val,hG,hQ,he,gradTest_ae Ω (p*f) (hp.mul hf) hk]
    with x hx hu hv hg hQ' hp' hd
  have hm : gradient (p*f) x = p x • gradient f x + f x • gradient p x := by
    change gradMap (fderiv ℝ (p*f) x) = p x • gradMap (fderiv ℝ f x) +
      f x • gradMap (fderiv ℝ p x)
    rw [fderiv_mul (hp.differentiable (by simp) x) (hf.differentiable (by simp) x),
      map_add,map_smul,map_smul]
  rw [hx,hu,hv,hg,hQ',← hp',hd,hm,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,add_comm]

private theorem smooth_lap_test (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f)
    (hG : ∀ᵐ x ∂volume.restrict Ω, G x = gradient f x)
    (hL : ∀ᵐ x ∂volume.restrict Ω, L x = divergence (gradient f) x) (q : TestSpace Ω) :
    ⟪testGrad Ω q,G⟫_ℝ = -⟪q.val,L⟫_ℝ := by
  obtain ⟨χ,hχ,hk,_,he,_⟩ := smooth_restriction dom.bounded.isCompact_closure
    isOpen_univ (subset_univ _) (contDiffOn_const (c := (1:ℝ)))
  let X := χ • gradient f
  have hX : ContDiff ℝ ∞ X := hχ.smul (smooth_gradient hf)
  have hx : HasCompactSupport X := hk.smul_right
  have hnear (x : Plane) (h : x ∈ Ω) : X =ᶠ[𝓝 x] gradient f := by
    filter_upwards [dom.isOpen.eventually_mem h] with y hy
    rw [show X y = χ y • gradient f y from rfl,he (subset_closure hy),one_smul]
  obtain ⟨hp,k,hs,he'⟩ := representative_represents q
  have hz : ZeroTraceGradient q.val (testGrad Ω q) :=
    gradient_zeroTrace _ hp k hs _ he'
  rw [real_inner_comm,L2.inner_def,L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) ((hz X hX hx).trans ?_)
  · filter_upwards [hG,ae_restrict_mem dom.isOpen.measurableSet] with x hg hm
    rw [hg,(hnear x hm).self_of_nhds]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hL,ae_restrict_mem dom.isOpen.measurableSet] with x hl hm
    rw [hl,Real.inner_apply,divergence,divergence,(hnear x hm).fderiv_eq (𝕜 := ℝ)]

theorem tube_spatial (dom : Domain Ω Γ) {D : Scalar Ω →L[ℝ] H Ω}
    (hd : DriftMultiplier D) (κ η M : ℝ) (z : Vec) (r : ℝ) {Q L : Scalar Ω} {G : H Ω}
    (hQ : ∀ᵐ x ∂volume.restrict Ω, Q x = tubeCap κ η M z r x)
    (hG : ∀ᵐ x ∂volume.restrict Ω, G x = gradient (tubeCap κ η M z r) x)
    (hL : ∀ᵐ x ∂volume.restrict Ω, L x = tubeLap κ M z r x)
    (q : TestSpace Ω) :
    ⟪testGrad Ω q,D Q - κ • G⟫_ℝ = -⟪G,D q.val⟫_ℝ + κ * ⟪q.val,L⟫_ℝ := by
  have hs := tubeCap_smooth κ η M z r
  have hl : ∀ᵐ x ∂volume.restrict Ω, L x = divergence (gradient (tubeCap κ η M z r)) x := by
    filter_upwards [hL] with x hx
    rw [tubeCap_lap,hx]
  rw [inner_sub_right,real_inner_smul_right,smooth_drift_test hd hs hQ hG,
    smooth_lap_test dom hs hG hl,mul_neg,sub_neg_eq_add]

end LocalizedBoundary
