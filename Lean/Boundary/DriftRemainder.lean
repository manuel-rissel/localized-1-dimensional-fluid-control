module
public import Boundary.DrivenComparison
public import Boundary.MultiplierNorm

/-!
# The small velocity contribution from the homogeneous Dirichlet problem

Curl inversion maps the Dirichlet gradient to a velocity multiplier.
Its operator norm is a pointwise spatial bound. Thus the dissipation
estimate suffices to control the time integral of the scaled velocity.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Filter MeasureTheory
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {ν b S δ : ℝ} {F : ℝ → H Ω}

def CurlBound (h : Domain Ω Γ) (S : ℝ) (z : ℝ → Scalar Ω) (m : ℝ → ℝ) : Prop :=
  MemLp m 2 (volume.restrict (Icc 0 S)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 S), 0 ≤ m t ∧
      ∀ᵐ y ∂volume.restrict Ω, ‖val Ω (reconstruction h.curl_bijective (z t)) y‖ ≤ m t

omit spatialPair in
theorem Domain.curl_bound (h : Domain Ω Γ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (z : ℝ → Scalar Ω) (G : ℝ → H Ω),
      MemLp G 2 (volume.restrict (Icc 0 S)) →
      (∀ᵐ t ∂volume.restrict (Icc 0 S), DirichletGraph (z t) (G t)) →
      CurlBound h S z (fun t => L * ‖G t‖) := by
  obtain ⟨A,hA⟩ := h.curl_multiplier
  refine ⟨‖A‖,A.opNorm_nonneg,fun z G hm hg => ⟨hm.norm.const_mul _,?_⟩⟩
  filter_upwards [hg] with t ht
  refine ⟨mul_nonneg A.opNorm_nonneg (norm_nonneg _),?_⟩
  filter_upwards [multiplier_norm (A (G t)) _ (hA ht)] with y hy
  exact hy.trans (A.le_opNorm _)

/-- The scale, and hence the initial curl, may vary with the parameter. -/
theorem matched_energy {a d : ℝ → ℝ → ℝ} {u : ℝ → H Ω} {y : ℝ → X Ω}
    {z v : ℝ → ℝ → Scalar Ω} (hν : 0 < ν) (hS : 0 < S) (hb : 0 < b)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hy : Tendsto (fun δ : ℝ => curl Ω (y (b-δ*S))) (𝓝[>] 0) (𝓝 (curl Ω (y b))))
    (he : ∀ᶠ δ in 𝓝[>] (0:ℝ), Matched l ν b S δ F (y (b-δ*S)) (a δ) (d δ)
      (u δ) (z δ) (v δ)) :
    ∃ (B : ℝ) (m : ℝ → ℝ → ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ),
      CurlBound w.mean.dom S (z δ) (m δ) ∧
      δ * (∫ t in (0:ℝ)..S, m δ t ^ 2) ≤ B ∧
      ‖v δ S‖^2 ≤ ν⁻¹ * ∫ t in b - δ*S..b, ‖F t‖^2 := by
  obtain ⟨L,hL,hM⟩ := w.mean.dom.curl_bound (S := S)
  let B := ‖curl Ω (y b)‖^2 + 1
  have ht : Tendsto (fun δ : ℝ => b - δ*S) (𝓝[>] 0) (𝓝 b) := by
    have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul, sub_zero] using (h0.mul_const S).const_sub b
  have hs := (compressed_force_integral hS.le hb le_rfl hf).const_mul ν⁻¹
  have hinit := ((hy.norm.pow 2).add hs).eventually
    (gt_mem_nhds (show ‖curl Ω (y b)‖^2 + ν⁻¹ * 0 < B by simp [B]))
  have hc : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ m : ℝ → ℝ, CurlBound w.mean.dom S (z δ) m ∧
      δ * (∫ t in (0:ℝ)..S, m t ^ 2) ≤ L^2 * (ν⁻¹ * B) ∧
      ‖v δ S‖^2 ≤ ν⁻¹ * ∫ t in b - δ*S..b, ‖F t‖^2 := by
    filter_upwards [he,hinit,ht.eventually (lt_mem_nhds hb),self_mem_nhdsWithin]
      with δ hd hstart ha hδ
    obtain ⟨s,_,_,D,G,V,_,hz,h₀,hv,h₁⟩ := hd
    have hδ' : 0 < δ := hδ
    have hforce := fastTime_memLp hδ' hS.le ha.le le_rfl hf
    have hbulk := (hz.parabolic hforce).energy.estimate hν hδ' ha.le le_rfl hf
      (right_mem_Icc.mpr hS.le)
    rw [h₀] at hbulk
    have hdiss : δ * (∫ t in (0:ℝ)..S, ‖G t‖^2) ≤ ν⁻¹ * B := by
      apply le_of_mul_le_mul_left _ hν
      rw [← mul_assoc ν ν⁻¹, mul_inv_cancel₀ hν.ne', one_mul, ← mul_assoc, mul_comm ν δ]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hbulk.trans hstart.le)
    refine ⟨_,hM _ G hz.dissipation hz.gradient,?_,
      (hv.parabolic hforce).energy.force_only h₁ hν hδ' ha.le le_rfl hf
        (right_mem_Icc.mpr hS.le)⟩
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hdiss (sq_nonneg _)
  obtain ⟨A,hA,h⟩ := eventually_iff_exists_mem.mp hc
  choose! m hm using h
  exact ⟨_,m,mem_of_superset hA hm⟩

end LocalizedBoundary
