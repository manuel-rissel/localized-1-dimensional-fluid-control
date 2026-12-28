module
public import SingleControl.ListCutoffNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint smooth families avoiding a finite set of times -/
@[expose] public noncomputable section
namespace SingleControl.Joint
open Filter Set MeasureTheory Function Trim
open scoped Topology ContDiff

theorem small_hole {δ : ℝ} (hd : 0 < δ) (M C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ M*ε*C ≤ 1 ∧ 2*(M*ε) < δ ∧ (M+1+M)*(2*(M*ε)) ≤ δ := by
  have h : Tendsto (fun ε : ℝ => M*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0:ℝ))) (s := Ioi (0:ℝ))).const_mul M
  have h₁ := h.mul_const C
  have h₂ := h.const_mul 2
  have h₃ := h₂.const_mul (M+1+M)
  simp only [mul_zero,zero_mul] at h₁ h₂ h₃
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  filter_upwards [self_mem_nhdsWithin, h₁.eventually (gt_mem_nhds zero_lt_one),
    h₂.eventually (gt_mem_nhds hd), h₃.eventually (gt_mem_nhds hd)] with ε he h1 h2 h3
  exact ⟨he,h1.le,h2,h3.le⟩

theorem cutoff {L : Type} [TopologicalSpace L] {T b δ M : ℝ} {I : Set ℝ}
    {A : L → ℝ → ℝ} (ht : 0 < T) (hb : b ∈ Ioo 0 T) (S : Finset ℝ) (hd : 0 < δ)
    (hA : Cone.Background T T I A) (hi : I ⊆ Ioo 0 b) (hm : ∀ i t, ‖A i t‖ ≤ M) :
    ∃ J A', Cone.Background T T J A' ∧ J ⊆ Ioo 0 b ∧ Disjoint J (S : Set ℝ) ∧
      (∀ i, Pulse.primitive (A' i) T = Pulse.primitive (A i) T) ∧
      (∀ i t, |Pulse.primitive (A' i) t - Pulse.primitive (A i) t| < δ) ∧
      (∀ i, ∫ t in Icc 0 T, ‖A' i t - A i t‖^2 ≤ δ) ∧
      (∀ i t, ‖A' i t‖ ≤ M+1) := by
  obtain ⟨r⟩ := refund S hb
  obtain ⟨K,hk⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    r.smooth.continuous.continuousOn
  have hr (t) : ‖r.f t‖ ≤ K := by
    by_cases h : t ∈ tsupport r.f
    · exact hk t ⟨(r.supp h).1.1.le,((r.supp h).1.2.trans hb.2).le⟩
    rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    exact (norm_nonneg _).trans (hk 0 ⟨le_rfl,ht.le⟩)
  obtain ⟨ε,he,h1,h2,h3⟩ := small_hole hd M K
  obtain ⟨u⟩ := hole S he
  have hc i := (hA.valid i).smooth.continuous
  have hp i := (hA.valid i).compact
  have ha i := adjust_bound u r hr (hc i) (hp i) (hm i) h1
  have hf i := diff_int u r (hc i) (hp i)
  have he' i := diff_bound u r (hc i) (hp i) (hm i)
  refine ⟨_,_,family u r hb hA hi,inside u r hi,avoids u r I,fun i => total u r (hc i),?_,?_,ha⟩
  · intro i t
    rw [← prim_sub (adjust_cont u r (hc i)) (hc i), ← Real.norm_eq_abs]
    exact ((prim_bound (hf i) t).trans (he' i)).trans_lt h2
  · intro i
    have hm' : 0 ≤ M := (norm_nonneg _).trans (hm i 0)
    have hx (t) : ‖(adjust u r (A i) - A i) t‖ ≤ M+1+M :=
      (norm_sub_le _ _).trans (add_le_add (ha i t) (hm i t))
    exact (squared (hf i) hx T).trans
      ((mul_le_mul_of_nonneg_left (he' i) (by positivity)).trans h3)

end SingleControl.Joint

