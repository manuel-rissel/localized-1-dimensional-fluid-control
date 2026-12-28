module

public import Planar.WallEvolution.Rule

/-! # Linear dependence of the error on segment length -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

/-- Change the time variable to a unit interval. -/
def onLeg (P : Motion Ω) (s d : ℝ) : Motion Ω where
  q r := P.q (s+d*r)
  r r := d • P.r (s+d*r)
  cont := P.cont.comp (continuous_const.add (continuous_const.mul continuous_id))
  slope := (continuous_const (y := d)).smul (P.slope.comp
    ((continuous_const (y := s)).add ((continuous_const (y := d)).mul continuous_id)))
  deriv r := by
    have h := (P.deriv (s+d*r)).scomp r (((hasDerivAt_id' r).const_mul d).const_add s)
    rw [mul_one] at h
    exact h

theorem leg_time (hst : s ≤ t) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    s + (t-s)*r ∈ Icc s t :=
  ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst) hr.1),
    by nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr hst) hr.2]⟩

theorem Approx.rescale (hp : Approx dom Y s t P ε) (hst : s < t) :
    Approx dom (scaled (t-s) (onLeg Y s (t-s))) 0 1 (onLeg P s (t-s)) ((t-s)*ε) := by
  intro r hr
  obtain ⟨hv,he⟩ := hp _ (leg_time hst.le hr)
  refine ⟨hv,?_⟩
  have hd := sub_pos.mpr hst
  have h (B D : Data Ω) (w : Scalar Ω) :
      defect 0 ((t-s) • B) D ((t-s) • w) = (t-s) • defect 0 B D w := by
    simp only [defect,linearized,zero_smul,zero_sub,Prod.smul_snd,Prod.smul_fst,
      smul_apply,map_smul,smul_sub,smul_neg,smul_add]
  simp only [scaled,onLeg,h,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  exact mul_lt_mul_of_pos_left he hd

def price (S a : ℝ) := Real.exp (a*S+1)

/-- The perturbation error is proportional to the length of the
interval. The coefficient is uniform even at the diagonal. -/
theorem small_leg (hp : Approx dom Y s t P ε) (hq : Approx dom Y s t Q δ)
    (h : BoundedBy Y 0 S a) (ha : 0 < a) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ S) :
    dist (P.q t).1 (Q.q t).1 ^ 2 ≤ price S a *
      (dist (P.q s).1 (Q.q s).1 ^ 2 + ((t-s)*ε + (t-s)*δ)^2) := by
  have hb : BoundedBy (scaled (t-s) (onLeg Y s (t-s))) 0 1 (a*S+1) := by
    intro r hr
    have h₁ := h _ (Icc_subset_Icc hs ht (leg_time hst.le hr))
    have hd := sub_pos.mpr hst
    simp only [scaled,onLeg,Prod.smul_snd,Prod.smul_fst,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    nlinarith only [mul_lt_mul_of_pos_left h₁ hd,hd,mul_le_mul_of_nonneg_left
      (show t-s ≤ S by linarith) ha.le]
  have he := estimate (hp.rescale hst) (hq.rescale hst) hb (left_mem_Icc.mpr zero_le_one)
  simpa only [onLeg,mul_one,add_sub_cancel,mul_zero,add_zero,sub_zero,price] using he

theorem price_pos (S a : ℝ) : 0 < price S a := Real.exp_pos _

theorem Approx.subinterval (hp : Approx dom Y s S P ε) {t T : ℝ} (ht : s ≤ t) (hT : T ≤ S) :
    Approx dom Y t T P ε := fun _ hr => hp _ (Icc_subset_Icc ht hT hr)

theorem track (h : BoundedBy Y 0 S a) (ha : 0 < a) (hs : 0 ≤ s) (hs' : s ≤ S)
    (hp : Approx dom Y s S P ε) (hv : Response dom Y s S v z) :
    dist (P.q S).1 (curl Ω z) ^ 2 ≤ price S a *
      (dist (P.q s).1 (curl Ω v) ^ 2 + ε^2) := by
  obtain ⟨Q,hQ,hi,he⟩ := seq_response hv
  have hh := ((((tendsto_const_nhds (x := (P.q s).1)).dist hi).pow 2).add
    ((tendsto_const_nhds (x := ε)).add radius_limit |>.pow 2)).const_mul (Real.exp (a*(S-s)))
  have h₁ := le_of_tendsto_of_tendsto' (((tendsto_const_nhds (x := (P.q S).1)).dist he).pow 2)
    hh (fun n => estimate hp (hQ n) h ⟨hs,hs'⟩)
  rw [add_zero] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))

/-- Compare two responses to the same terminal time by inserting a
smooth approximate solution between their starting times. -/
theorem bridge (h : BoundedBy Y 0 S a) (ha : 0 < a) (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ S) (hε : 0 < ε) (hp : Approx dom Y s t P ε)
    (hv : Response dom Y s S v z) (hu : Response dom Y t S u w)
    (hi : (P.q s).1 = curl Ω v) (he : (P.q t).1 = curl Ω u) :
    dist (curl Ω z) (curl Ω w) ≤ price S a * ((t-s) * ε) := by
  obtain ⟨Q,hQ,hi',he'⟩ := seq_response hv
  have h₁ (n : ℕ) : dist ((Q n).q S).1 (curl Ω w)^2 ≤ price S a *
      (price S a * (dist ((Q n).q s).1 (curl Ω v)^2 +
        ((t-s)*radius n + (t-s)*ε)^2) + (radius n)^2) := by
    refine (track h ha (hs.trans hst.le) ht ((hQ n).subinterval hst.le le_rfl) hu).trans ?_
    apply mul_le_mul_of_nonneg_left _ (price_pos S a).le
    apply add_le_add_left
    rw [← hi,← he]
    exact small_leg ((hQ n).subinterval le_rfl ht) hp h ha hs hst ht
  have hl := (((((hi'.dist (tendsto_const_nhds (x := curl Ω v))).pow 2).add
    (((radius_limit.const_mul (t-s)).add_const ((t-s)*ε)).pow 2)).const_mul (price S a)).add
    (radius_limit.pow 2)).const_mul (price S a)
  have h₂ := le_of_tendsto_of_tendsto'
    ((he'.dist (tendsto_const_nhds (x := curl Ω w))).pow 2) hl h₁
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (price_pos S a).le
    (mul_nonneg (sub_nonneg.mpr hst.le) hε.le))).mp
  simpa only [dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,add_zero,
    mul_pow,← mul_assoc,← sq] using h₂

end Planar.Interior.WallEvolution
