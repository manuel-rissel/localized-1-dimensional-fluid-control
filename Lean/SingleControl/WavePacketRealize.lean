module
public import SingleControl.WavePacketLeg
public import SingleControl.WavePacketLift
public import SingleControl.WavePacketQuad
public import SingleControl.WavePacketUpgrade
public import SingleControl.WavePacketShift
public import SingleControl.WavePacketTranslated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Lie induction and its locally uniform closure -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word
open Filter Set Metric
open scoped ContDiff Topology

variable {U : Set ℝ} {S : Set VF} {X Y : VF}

theorem realizes_zero (S : Set VF) : Realizes S 0 := by
  intro a R _ ε he
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine ⟨[],fun x _ => ⟨x,.nil (mem_ball_self he),?_⟩⟩
  simpa using mul_nonneg he.le (show 0 ≤ s from (show 0 < s from hs).le)

theorem realizes_term (P : Term U) : Realizes (elementary U) (lift P) := by
  induction P with
  | zero => rw [lift_zero]; exact realizes_zero _
  | leaf n hn sine a =>
    exact realizes_leaf (lift_smooth _) ⟨n,hn,sine,a,rfl⟩
  | scale c P ih =>
    intro a
    rw [lift_scale,smul_smul]
    exact ih (a*c)
  | add P Q h k =>
    rw [lift_add]
    exact realizes_add (lift_smooth P) (lift_smooth Q) h k
  | comm P Q h k =>
    rw [lift_comm]
    exact realizes_bracket (lift_smooth P) (lift_smooth Q)
      (fun a => step_second (contDiff_const.smul (lift_smooth P)) (h a))
      (fun a => step_second (contDiff_const.smul (lift_smooth Q)) (k a))

theorem realizes_limit
    (h : ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ →
      ∃ X : VF, Realizes S X ∧ ∀ x : E, ‖x‖ ≤ R → dist (X x) (Y x) ≤ δ) :
    Realizes S Y := by
  intro a R hR ε hε
  let δ := ε/2 / (|a|+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hb : |a| * δ ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
      (mul_div_cancel₀ _ (by positivity : |a|+1 ≠ 0))
  obtain ⟨X,hX,ha⟩ := h R hR δ hd
  filter_upwards [hX a R hR (ε/2) (half_pos hε),self_mem_nhdsWithin] with s hs hs'
  have hs₀ : 0 < s := hs'
  obtain ⟨W,hW⟩ := hs
  refine ⟨W,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := hW x hx
  refine ⟨y,hy.mono (ball_subset_ball (half_le_self hε.le)),?_⟩
  apply (dist_triangle y (x + s • (a • X) x) _).trans
  rw [dist_add_left,Pi.smul_apply,Pi.smul_apply,dist_eq_norm (s • _),
    ← smul_sub,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hs₀,← dist_eq_norm]
  have hd' := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (ha x hx)
    (abs_nonneg a)).trans hb) hs₀.le
  simp only [Pi.smul_apply] at he
  linarith only [hd',he]

def level (k : ℕ) (a : ℕ → Slow U) (b : ℝ × ℝ) :=
  ∑ r ∈ Finset.range k, a r b.2 * b.1^(r+2)

theorem level_smooth (k : ℕ) (a : ℕ → Slow U) : ContDiff ℝ ∞ (level k a) :=
  ContDiff.sum (fun r _ => ((a r).smooth.comp contDiff_snd).mul (contDiff_fst.pow _))

/-- The polynomial extension to arbitrary (weight,level) is smooth even
where the original branch weights have no regular extension. -/
theorem realizes_target {H : Ham} (k : ℕ) (a : ℕ → Slow U) (ρ : Slow U)
    (hρ : ∀ r, ∀ t ∈ tsupport (a r), ρ t = 1)
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    {R : ℝ} (hr : 0 < R) (hz : ∀ x D, R ≤ D → H x D = 0) :
    Realizes (elementary U) (target (level k a) H) := by
  apply realizes_limit
  intro M hm δ hd
  obtain ⟨B,hb⟩ := (isCompact_closedBall (0:ℝ × ℝ) M).exists_bound_of_continuousOn
    (level_smooth k a).continuous.continuousOn
  have hb' : 0 ≤ B := (norm_nonneg _).trans (hb 0 (mem_closedBall_self hm.le))
  have hd' : 0 < δ / (B+1) := by positivity
  obtain ⟨L,hl,ho⟩ := offset_lower M hm
  obtain ⟨G,hg,he⟩ := shifted_spectrum k h hp hr hz L hl hd'
  obtain ⟨P,_,eP⟩ := hg.synthesize a ρ hρ
  refine ⟨lift P,realizes_term P,?_⟩
  intro y hy
  have h₁ := hb y.1.1 (mem_closedBall_zero_iff.mpr
    ((norm_fst_le y.1).trans ((norm_fst_le y).trans hy)))
  have h₃ : P.evalField y.1.1.1 y.1.1.2 = level k a y.1.1 • field G := by
    rw [Term.evalField_eq,eP]
    exact field_scale _ _
  by_cases hq : y.1.2 = 0
  · simp [lift,target,translated,hq,hd.le]
  have h₂ := ho y hy hq
  simp only [lift,target,translated,hq,ite_false,h₃,Pi.smul_apply]
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,← smul_sub,norm_smul]
  exact (mul_le_mul (h₁.trans (le_add_of_nonneg_right zero_le_one))
    (by rw [norm_sub_rev]; exact he _ h₂) (norm_nonneg _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))

end SingleControl.WavePacket.Word
