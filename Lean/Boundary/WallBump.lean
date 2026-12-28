module
public import Boundary.GraphBoundary

/-!
# A test with a one-sided directional derivative at the wall

In the normal coordinate take a smooth bump and subtract its translate
towards the exterior. The difference has zero integral and therefore has
a compactly supported primitive. A narrow tangential cutoff places the
negative part of the derivative entirely outside the fluid.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Metric Spatial Filter
open scoped Topology ContDiff

private theorem normal_bump (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧
      (∀ t, p t ≠ 0 → dist t a ≤ r) ∧
      (∀ t, t < a + r/4 → 0 ≤ deriv p t) ∧ 0 < deriv p a := by
  have hq : 0 < r/4 := by positivity
  let χ : ContDiffBump a := ⟨r/4/2,r/4,half_pos hq,half_lt_self hq⟩
  let F (t : ℝ) := ∫ s in (0:ℝ)..t, χ s
  have hd (t : ℝ) : HasDerivAt F (χ t) t :=
    intervalIntegral.integral_hasDerivAt_right (χ.continuous.intervalIntegrable 0 t)
      χ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter χ.continuous.continuousAt
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (hd t).differentiableAt,?_⟩
    rw [show deriv F = χ by exact funext fun t => (hd t).deriv]
    exact χ.contDiff
  let p (t : ℝ) := F t - F (t-r/2)
  have hp (t : ℝ) (ht : t < a + r/4) : deriv p t = χ t := by
    have hz : χ (t-r/2) = 0 := by
      apply χ.zero_of_le_dist
      change r/4 ≤ dist (t-r/2) a
      rw [Real.dist_eq]
      linarith [neg_le_abs (t-r/2-a)]
    have h := (hd t).sub ((hd (t-r/2)).comp t ((hasDerivAt_id' t).sub_const (r/2)))
    simpa only [hz,zero_mul,sub_zero] using! h.deriv
  refine ⟨p,hF.sub (hF.comp (contDiff_id.sub contDiff_const)),?_,?_,?_⟩
  · intro t ht
    by_contra! h
    rw [Real.dist_eq] at h
    have he : (∫ s in (t-r/2)..t, χ s) = ∫ _s in (t-r/2)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith : t-r/2 ≤ t)] at hs
      apply χ.zero_of_le_dist
      change r/4 ≤ dist s a
      rw [Real.dist_eq]
      rcases lt_abs.mp h with h|h
      · linarith [hs.1,le_abs_self (s-a)]
      · linarith [hs.2,neg_le_abs (s-a)]
    have hj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (χ.continuous.intervalIntegrable 0 (t-r/2)) (χ.continuous.intervalIntegrable (t-r/2) t)
    rw [he] at hj
    simp only [intervalIntegral.integral_zero,add_zero] at hj
    exact ht (sub_eq_zero.mpr hj.symm)
  · intro t ht
    rw [hp t ht]
    exact χ.nonneg
  · rw [hp a (by linarith),χ.eventuallyEq_one.self_of_nhds]
    exact one_pos

theorem Domain.wall_bump {Ω Γ : Set Plane} (h : Domain Ω Γ) {x : Plane}
    (hx : x ∈ frontier Ω) {U : Set Plane} (hU : U ∈ 𝓝 x) :
    ∃ (q : Plane → ℝ) (v : Plane), ContDiff ℝ (⊤ : ℕ∞) q ∧ HasCompactSupport q ∧
      tsupport q ⊆ U ∧ (∀ y ∈ Ω, 0 ≤ fderiv ℝ q y v) ∧ 0 < fderiv ℝ q x v := by
  obtain ⟨ρ,hρ,h₀,hn,hs⟩ := h.smooth x hx
  obtain ⟨A,f,hf,ha,he⟩ := Arc.linear_graph hρ h₀ hn hs
  have hw : ∀ᶠ z in 𝓝 (A x), A.symm z ∈ U ∧
      (A.symm z ∈ Ω ↔ f z.2 < -z.1) := by
    have ht : Tendsto A.symm (𝓝 (A x)) (𝓝 x) := by
      simpa using A.symm.continuous.continuousAt.tendsto (x := A x)
    filter_upwards [ht.eventually ((show ∀ᶠ y in 𝓝 x, y ∈ U from hU).and he)]
      with z hz
    simpa only [A.apply_symm_apply] using hz
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hw
  let K := A ⁻¹' closedBall (A x) r
  have hK : IsCompact K := A.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hk (y : Plane) (hy : y ∈ K) : y ∈ U ∧ (y ∈ Ω ↔ f (A y).2 < -(A y).1) := by
    simpa only [mem_ofPred_eq,A.symm_apply_apply] using hb (show A y ∈ closedBall (A x) r from hy)
  have hnear : ∀ᶠ s in 𝓝 (A x).2, -(A x).1 - r/4 < f s :=
    hf.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ,hδ,hs'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (A x).2 hr) hnear)
  let β : ContDiffBump (A x).2 := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  have ht {s : ℝ} (hs : β s ≠ 0) : dist s (A x).2 < r ∧ -(A x).1 - r/4 < f s :=
    hs' (show s ∈ ball (A x).2 δ from lt_of_not_ge fun he => hs (β.zero_of_le_dist he))
  obtain ⟨p,hp,hps,hpd,hpx⟩ := normal_bump (A x).1 hr
  let q (y : Plane) := p (A y).1 * β (A y).2
  let v := A.symm (1,0)
  have hq : ContDiff ℝ ∞ q :=
    (hp.comp A.contDiff.fst).mul (β.contDiff.comp A.contDiff.snd)
  have hsub : tsupport q ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    have hm := mul_ne_zero_iff.mp (show p (A y).1 * β (A y).2 ≠ 0 from hy)
    change dist (A y) (A x) ≤ r
    rw [Prod.dist_eq]
    exact max_le (hps _ hm.1) (ht hm.2).1.le
  have hd (y : Plane) : fderiv ℝ q y v = deriv p (A y).1 * β (A y).2 := by
    have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
    have hq' : HasDerivAt (fun t : ℝ => q (y + t • v)) (fderiv ℝ q y v) 0 := by
      simpa only [Function.comp_def,zero_smul,add_zero] using!
        ((hq.differentiable (by simp) (y + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl)
    have hline : (fun t : ℝ => q (y + t • v)) = fun t => p ((A y).1 + t) * β (A y).2 := by
      ext t
      simp [q,v]
    rw [hline] at hq'
    have hder := ((hp.differentiable (by simp) ((A y).1+0)).hasDerivAt.comp 0
      ((hasDerivAt_id' (0:ℝ)).const_add (A y).1)).mul_const (β (A y).2)
    simpa only [add_zero,mul_one] using hq'.unique hder
  refine ⟨q,v,hq,hK.of_isClosed_subset (isClosed_tsupport q) hsub,
    fun y hy => (hk y (hsub hy)).1,?_,?_⟩
  · intro y hy
    by_cases hys : y ∈ tsupport q
    · rw [hd]
      by_cases hβ : β (A y).2 = 0
      · simp [hβ]
      exact mul_nonneg (hpd _ (by linarith [(ht hβ).2,(hk y (hsub hys)).2.mp hy])) β.nonneg
    · simp [fderiv_of_notMem_tsupport ℝ hys]
  · rw [hd,β.eventuallyEq_one.self_of_nhds]
    simpa using hpx

end LocalizedBoundary
