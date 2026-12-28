module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.WallBump
public import Boundary.Equation
public import FlowAnalysis.PhysicalStress

/-!
# Classical values of a smooth zero-trace function

At a wall point where the function does not vanish, divide a local bump
by it and test the weak gradient identity in a fixed direction. The
product rule would make the integral of the directional derivative of
the bump zero, contradicting its sign near the wall.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane}

private theorem gradient_product {ψ : Scalar Ω} {G : H Ω} (hz : ZeroTraceGradient ψ G)
    {u : Plane → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (he : ψ =ᵐ[volume.restrict Ω] u) (hd : G =ᵐ[volume.restrict Ω] gradient u)
    {p : Plane → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hk : HasCompactSupport p)
    (v : Plane) : (∫ y in Ω, fderiv ℝ (p * u) y v) = 0 := by
  let φ := fun z => p z • vector v
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hp.smul contDiff_const
  have kφ : HasCompactSupport φ := hk.smul_right (f' := fun _ => vector v)
  have h₁ (y : Plane) : ⟪φ y,gradient u y⟫_ℝ = p y * fderiv ℝ u y v := by
    rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ u y) v]
    simp [φ,PiLp.inner_apply,Fin.sum_univ_two,vector]
    ring
  have h₂ (y : Plane) : divergence φ y = fderiv ℝ p y v := by
    have h : fderiv ℝ φ y = (fderiv ℝ p y).smulRight (vector v) :=
      ((hp.differentiable (by simp) y).hasFDerivAt.smul_const (vector v)).fderiv
    rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ p y) v]
    simp [divergence,Fin.sum_univ_two,h,vector,axis,mul_comm]
  have h₃ : (∫ y in Ω, p y * fderiv ℝ u y v) = -(∫ y in Ω, u y * fderiv ℝ p y v) := by
    calc
      _ = ∫ y in Ω, ⟪φ y, G y⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [hd] with y hy
        rw [hy,h₁]
      _ = _ := by
        rw [hz φ hφ kφ]
        congr 1
        apply integral_congr_ae
        filter_upwards [he] with y hy
        rw [hy,h₂]
  have h₄ : Integrable (fun y => p y * fderiv ℝ u y v) :=
    (hp.continuous.mul
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hk.mul_right (f' := fun y => fderiv ℝ u y v))
  have h₅ : Integrable (fun y => u y * fderiv ℝ p y v) :=
    (hu.continuous.mul
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hk.fderiv_apply ℝ v).mul_left (f := u))
  calc
    _ = ∫ y in Ω, p y * fderiv ℝ u y v + u y * fderiv ℝ p y v := by
      apply integral_congr_ae
      filter_upwards with y
      rw [fderiv_mul (hp.differentiable (by simp) y) (hu.differentiable (by simp) y)]
      rfl
    _ = 0 := by rw [integral_add h₄.integrableOn h₅.integrableOn,h₃,neg_add_cancel]

/-- A classical representative of a weak zero-trace function vanishes at every wall point. -/
theorem Domain.wall_value (h : Domain Ω Γ) {ψ : Scalar Ω} {G : H Ω}
    (hz : ZeroTraceGradient ψ G) {u : Plane → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (he : ψ =ᵐ[volume.restrict Ω] u) (hd : G =ᵐ[volume.restrict Ω] gradient u)
    (x : Plane) (hx : x ∈ frontier Ω) : u x = 0 := by
  by_contra hne
  obtain ⟨q,v,hq,hk,hs,hn,hx'⟩ := h.wall_bump hx (U := Function.support u)
    (hu.continuous.isOpen_support.mem_nhds hne)
  let p := q / u
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hmem : z ∈ tsupport q
    · exact hq.contDiffAt.div hu.contDiffAt (hs hmem)
    · apply (contDiff_const (c := (0:ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hmem] with y hy
      simp [p,hy]
  have hk' : HasCompactSupport p := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro y hy
    by_contra hm
    exact hy (by simp [p,image_eq_zero_of_notMem_tsupport hm])
  have heq : p * u = q := by
    funext y
    by_cases hy : y ∈ tsupport q
    · exact div_mul_cancel₀ _ (hs hy)
    · simp [p,image_eq_zero_of_notMem_tsupport hy]
  have hi := gradient_product hz hu he hd hp hk' v
  rw [heq] at hi
  have hc : Continuous (fun y => fderiv ℝ q y v) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpos : 0 < ∫ y in Ω, fderiv ℝ q y v := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _
      (hc.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ v)).integrableOn).mpr
    · exact (hc.isOpen_support.inter h.isOpen).measure_pos volume
        (mem_closure_iff.mp hx.1 _ hc.isOpen_support hx'.ne')
    · filter_upwards [ae_restrict_mem h.isOpen.measurableSet] with y hy
      exact hn y hy
  exact hpos.ne' hi

end LocalizedBoundary
