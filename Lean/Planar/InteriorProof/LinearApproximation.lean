module

public import Planar.InteriorProof.CorrectionStep

/-! # Uniform compact-family approximation for the linearized equation -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {K : Type} [MetricSpace K] [CompactSpace K] {S ν a E c δ : ℝ}
  {dom : Domain Ω Γ} {Y : Motion Ω} {Z : Curve Ω K}

theorem improve_n (hp : Rich dom Y S) (ha : 0 < a) (hbound : BoundedBy Y 0 S a)
    (hE : 0 < E) (hg : Good dom S Z) (hz : Within ν Y Z S (8*a) E) (n : ℕ) :
    ∃ U : Curve Ω K, Good dom S U ∧ (∀ k, (U.q (S,k)).1 = (Z.q (S,k)).1) ∧
      Within ν Y U S (8*a) ((1/2)^n*E) := by
  induction n with
  | zero => exact ⟨Z,hg,fun _ => rfl,by simpa using hz⟩
  | succ n ih =>
    obtain ⟨U,hu,he,hw⟩ := ih
    obtain ⟨V,hv,he',hw'⟩ := improve hp ha hbound (by positivity) hu hw
    refine ⟨V,hv,fun k => (he' k).trans (he k),?_⟩
    rwa [show (1/2:ℝ)^(n+1)*E = ((1/2)^n*E)/2 by ring]

theorem initial_error (ν B S : ℝ) (Y : Motion Ω) (Z : Curve Ω K) :
    ∃ E : ℝ, 0 < E ∧ Within ν Y Z S B E := by
  have hf : Continuous (fun x : ℝ × K => weight B S x.1 * ‖linError ν Y Z x‖) :=
    ((continuous_iff_continuousAt.mpr fun t => (weight_deriv B S t).continuousAt).comp
      continuous_fst).mul (linError_continuous ν Y Z).norm
  have hi : IsCompact (Icc 0 S ×ˢ (univ : Set K)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨b,hb⟩ := hi.bddAbove_image hf.continuousOn
  refine ⟨max b 0 + 1,by positivity,?_⟩
  intro t ht k
  exact (hb (mem_image_of_mem _ (show (t,k) ∈ Icc 0 S ×ˢ (univ : Set K)
    from ⟨ht,mem_univ _⟩))).trans ((le_max_left b 0).trans (le_add_of_nonneg_right zero_le_one))

/-- Finite iteration yields a family of compactly supported tests.
There is no passage to a spatially smooth limit. -/
theorem Rich.correct (hp : Rich dom Y S) (hg : Good dom S Z) (ν : ℝ) (hc : 0 < c) :
    ∃ U : Curve Ω K, Accuracy dom ν Y U 0 S c ∧
      ∀ k, (U.q (S,k)).1 = (Z.q (S,k)).1 := by
  obtain ⟨a,ha,hb⟩ := exists_bound Y 0 S
  have hB : 0 < 8*a := by positivity
  obtain ⟨E,hE,he⟩ := initial_error ν (8*a) S Y Z
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n * E) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).mul_const E
  obtain ⟨n,hn⟩ := (ht.eventually
    (gt_mem_nhds (mul_pos (weight_pos (8*a) S 0) hc))).exists
  obtain ⟨U,hu,he',hw⟩ := improve_n hp ha hb hE hg he n
  refine ⟨U,?_,he'⟩
  intro t hts k
  have hm : weight (8*a) S 0 ≤ weight (8*a) S t :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hts.1]) hB.le)
  refine ⟨hu t hts k,?_⟩
  exact lt_of_mul_lt_mul_left
    ((hw t hts k).trans_lt (lt_of_lt_of_le hn (mul_le_mul_of_nonneg_right hm hc.le)))
    (weight_pos _ _ _).le

/-- Approximate the affine linearized equation at arbitrary viscosity,
for any compact family of prescribed terminal curls. -/
theorem Rich.approximate (hp : Rich dom Y S) (hS : 0 ≤ S)
    (ν : ℝ) {f : K → Scalar Ω} (hf : Continuous f) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ Z : Curve Ω K, Accuracy dom ν Y Z 0 S c ∧
      ∀ k, dist (Z.q (S,k)).1 (f k) ≤ δ := by
  obtain ⟨Z,hg,hz⟩ := hp.terminal hS hf hδ
  obtain ⟨U,hu,he⟩ := hp.correct hg ν hc
  exact ⟨U,hu,fun k => by rw [he]; exact hz k⟩

end Planar.Interior.Passage
