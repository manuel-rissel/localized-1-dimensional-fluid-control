module

public import Planar.InteriorProof.CarrierApproximation

/-! # A weighted L² estimate for terminal-value transport -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {K : Type} [MetricSpace K] {S B E : ℝ} {dom : Domain Ω Γ}
  {Y : Motion Ω} {W : Curve Ω K}

def weight (B S t : ℝ) := Real.exp (B*(t-S))

theorem weight_pos (B S t : ℝ) : 0 < weight B S t := Real.exp_pos _

theorem weight_le_one (hB : 0 < B) {t : ℝ} (ht : t ≤ S) : weight B S t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr ht))

theorem weight_deriv (B S t : ℝ) :
    HasDerivAt (weight B S) (weight B S t * B) t := by
  have h := (((hasDerivAt_id' t).sub_const S).const_mul B).exp
  rw [mul_one] at h
  exact h

private theorem max_right {g : ℝ → ℝ} {a x : ℝ} (hx : x ∈ Ico 0 S)
    (hm : ∀ u ∈ Icc 0 S, g u ≤ g x) (hd : HasDerivAt g a x) : a ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr hx.2)).filter_mono nhdsWithin_le_nhds] with t ht hlt
  have ht' : 0 < t := ht
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht'.le)
    (sub_nonpos.mpr (hm _ ⟨add_nonneg hx.1 ht'.le,by linarith⟩))

/-- At a positive maximum of the weighted norm the derivative of its
square cannot point up. The right derivative suffices at time zero. -/
theorem maximum_bound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : ℝ → V} (hg : Continuous g) (hend : g S = 0)
    (hB : 0 < B) (hE : 0 ≤ E)
    (hd : ∀ t ∈ Icc 0 S, ∃ d, HasDerivAt g d t ∧
      B*‖g t‖^2 - ‖g t‖*E ≤ ⟪g t,d⟫_ℝ)
    {u : ℝ} (hu : u ∈ Icc 0 S) : B * ‖g u‖ ≤ E := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu⟩ hg.norm.continuousOn
  refine (mul_le_mul_of_nonneg_left (hm hu) hB.le).trans ?_
  change B * ‖g t‖ ≤ E
  rcases ht.2.eq_or_lt with he|hl
  · rw [he,hend,norm_zero,mul_zero]
    exact hE
  obtain ⟨d,hd',he⟩ := hd t ht
  have hw := max_right (g := fun r => ‖g r‖^2) ⟨ht.1,hl⟩
    (fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hm hr) _) hd'.norm_sq
  by_contra! hn
  have hp : 0 < ‖g t‖ := pos_of_mul_pos_right (hE.trans_lt hn) hB.le
  nlinarith [mul_pos (sub_pos.mpr hn) hp]

theorem valid_cancel {Q : Data Ω} (h : Q ∈ valid dom) (q : Scalar Ω) :
    ⟪Q.1,Q.2.2.1 q⟫_ℝ = 0 := by
  obtain ⟨p,rfl⟩ := h
  let u := reconstruction dom.curl_bijective q
  have he := test_advection dom p u (Seed.graph p)
  rw [dom.advect_cancel u (Seed.graph p),show curl Ω u = q from curl_reconstruction _ _] at he
  exact he.symm

theorem weighted_material (hB : 0 < B) (hE : 0 ≤ E) (hw : Good dom S W)
    (hend : ∀ k, (W.q (S,k)).1 = 0)
    (hr : ∀ t ∈ Icc 0 S, ∀ k, weight B S t * ‖material Y W (t,k)‖ ≤ E)
    {u : ℝ} (hu : u ∈ Icc 0 S) (k : K) :
    B * (weight B S u * ‖(W.q (u,k)).1‖) ≤ E := by
  let g (t : ℝ) := weight B S t • (W.q (t,k)).1
  have hg : Continuous g :=
    (continuous_iff_continuousAt.mpr (fun t => (weight_deriv B S t).continuousAt)).smul
      (W.cont.comp (continuous_id.prodMk continuous_const)).fst
  have he : g S = 0 := by unfold g; rw [hend,smul_zero]
  have hnorm (t) : ‖g t‖ = weight B S t * ‖(W.q (t,k)).1‖ := by
    rw [show g t = weight B S t • (W.q (t,k)).1 from rfl,norm_smul,
      Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
  rw [← hnorm]
  refine maximum_bound hg he hB hE ?_ hu
  intro t ht
  have hd := (weight_deriv B S t).smul (W.deriv t k)
  refine ⟨_,hd,?_⟩
  have h := (abs_le.mp (abs_real_inner_le_norm (g t)
    (weight B S t • material Y W (t,k)))).1
  rw [norm_smul (weight B S t) (material Y W (t,k)), Real.norm_eq_abs,abs_of_pos (weight_pos B S t)] at h
  have hlow := (neg_le_neg (mul_le_mul_of_nonneg_left (hr t ht k) (norm_nonneg (g t)))).trans h
  have hc : ⟪g t,(W.q (t,k)).2.2.1 (Y.q t).1⟫_ℝ = 0 := by
    unfold g
    rw [real_inner_smul_left,valid_cancel (hw t ht k),mul_zero]
  rw [material,smul_add,inner_add_right,real_inner_smul_right,real_inner_smul_right, hc,mul_zero,add_zero] at hlow
  have hq : (weight B S t * B) • (W.q (t,k)).1 = B • g t := by
    rw [mul_comm,mul_smul]
  rw [hq,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith

end Planar.Interior.Passage
