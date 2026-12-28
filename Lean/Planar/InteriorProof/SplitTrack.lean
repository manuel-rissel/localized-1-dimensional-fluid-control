module

public import Planar.InteriorProof.ClockCost

/-! # Tracking a split schedule with an approximate insertion -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
variable {K : Type} [MetricSpace K] [CompactSpace K] {ν b r T C δ d D e R : ℝ}
  {F : ℝ → H Ω} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {L M M' N : C(K,X Ω)}

private theorem root_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hC : 0 < C) (hδ : 0 < δ) (hd : Real.exp d ≤ C^2) (he : e ≤ δ^2)
    (h : u^2 ≤ Real.exp d * (v^2 + e)) : u ≤ C * (v + δ) := by
  apply (sq_le_sq₀ hu (by positivity : 0 ≤ C * (v + δ))).mp
  rw [mul_pow]
  exact h.trans ((mul_le_mul_of_nonneg_left
    (show v^2 + e ≤ (v + δ)^2 by nlinarith) (Real.exp_pos d).le).trans
      (mul_le_mul_of_nonneg_right hd (sq_nonneg _)))

omit [CompactSpace K] in
/-- Allow three independent errors in curl, at launch, insertion and arrival. -/
theorem split_track (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (p : Schedule ν F E b L r M d e) (q : Schedule ν F E r M' T N D R)
    (hC : 0 < C) (hδ : 0 < δ) (hd : Real.exp (d+D) ≤ C^2) (he : e+R ≤ δ^2)
    (U V : C(K,X Ω))
    (hL : ∀ k, dist (curl Ω (U k)) (curl Ω (L k)) ≤ δ)
    (hM : ∀ k, dist (curl Ω (M k)) (curl Ω (M' k)) ≤ δ)
    (hN : ∀ k, dist (curl Ω (N k)) (curl Ω (V k)) ≤ δ)
    (A : C(K,X Ω)) :
    ∃ W, Program ν F E b A T W ∧ ∀ k,
      dist (curl Ω (W k)) (curl Ω (V k)) ≤
        C * (C * (dist (curl Ω (A k)) (curl Ω (U k)) + 2*δ) + 2*δ) + δ := by
  have hf' := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right q.bounds.1))
  obtain ⟨B,hB,hb'⟩ := p.track dom hν hb hf' A
  obtain ⟨W,hW,hw⟩ := q.track dom hν (hb.trans_le p.bounds.1) hf B
  refine ⟨W,hB.trans hW,fun k => ?_⟩
  have h₁ := root_bound dist_nonneg dist_nonneg hC hδ
    ((Real.exp_le_exp.mpr (le_add_of_nonneg_right q.bounds.2.1)).trans hd)
    ((le_add_of_nonneg_right q.bounds.2.2).trans he) (hb' k)
  have h₂ := root_bound dist_nonneg dist_nonneg hC hδ
    ((Real.exp_le_exp.mpr (le_add_of_nonneg_left p.bounds.2.1)).trans hd)
    ((le_add_of_nonneg_left p.bounds.2.2).trans he) (hw k)
  have h₃ := (dist_triangle (curl Ω (A k)) (curl Ω (U k)) (curl Ω (L k))).trans
    (add_le_add le_rfl (hL k))
  have h₄ := (dist_triangle (curl Ω (B k)) (curl Ω (M k)) (curl Ω (M' k))).trans
    (add_le_add h₁ (hM k))
  refine (dist_triangle _ (curl Ω (N k)) _).trans (add_le_add ?_ (hN k))
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  simp only [two_mul,← add_assoc]
  exact add_le_add (h₄.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₃ le_rfl) hC.le) le_rfl)) le_rfl

private theorem op_dist {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E →L[ℝ] G) (x y : E) :
    dist (f x) (f y) ≤ (‖f‖ + 1) * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact (f.le_opNorm _).trans (by gcongr; linarith)

def amp (dom : Domain Ω Γ) : ℝ := ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖ + 1

theorem amp_pos (dom : Domain Ω Γ) : 0 < amp dom := by unfold amp; positivity

theorem recover (dom : Domain Ω Γ) (hC : 0 < C) (hδ : 0 < δ)
    (A U W V : C(K,X Ω))
    (hw : ∀ k, dist (curl Ω (W k)) (curl Ω (V k)) ≤
        C * (C * (dist (curl Ω (A k)) (curl Ω (U k)) + 2*δ) + 2*δ) + δ) :
    dist V W ≤ amp dom*C^2*(‖curl Ω‖+1) * dist A U + amp dom * (2*C^2+2*C+1)*δ := by
  have hp := amp_pos dom
  rw [dist_comm]
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro k
  have hc := (op_dist (curl Ω) (A k) (U k)).trans (mul_le_mul_of_nonneg_left
    (ContinuousMap.dist_apply_le_dist k) (by positivity))
  have ht : dist (W k) (V k) ≤ amp dom * dist (curl Ω (W k)) (curl Ω (V k)) := by
    simpa only [amp, ContinuousLinearEquiv.coe_coe, reconstruction_curl] using op_dist
      (reconstruction dom.curl_bijective).toContinuousLinearMap (curl Ω (W k)) (curl Ω (V k))
  refine ht.trans ((mul_le_mul_of_nonneg_left (hw k) hp.le).trans ?_)
  calc
    _ ≤ amp dom * (C * (C * ((‖curl Ω‖+1) * dist A U + 2*δ) + 2*δ) + δ) := by gcongr
    _ = _ := by ring

end Planar.Interior.Passage
