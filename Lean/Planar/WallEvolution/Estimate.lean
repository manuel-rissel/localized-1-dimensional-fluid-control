module

public import Planar.Multiple.Return
public import Planar.WallFlow.Transport

/-! # Linearized Euler evolution on a bounded domain -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage

variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s S t a ε δ : ℝ} {v z : X Ω}

/-- A curve with a uniformly small residual in the homogeneous equation. -/
def Approx (dom : Domain Ω Γ) (Y : Motion Ω) (s S : ℝ) (P : Motion Ω) (ε : ℝ) : Prop :=
  ∀ t ∈ Icc s S, P.q t ∈ valid dom ∧ ‖defect 0 (Y.q t) (P.q t) (P.r t)‖ < ε

private theorem cancel {D : Data Ω} (hd : D ∈ valid dom) (y : Scalar Ω) :
    ⟪D.1,D.2.2.1 y⟫_ℝ = 0 := by
  obtain ⟨q,rfl⟩ := hd
  have h := test_advection dom q (reconstruction dom.curl_bijective y) (Seed.graph q)
  rw [dom.advect_cancel _ (Seed.graph q),curl_reconstruction] at h
  exact h.symm

theorem residual_bound {D : Data Ω} (hd : D ∈ valid dom) {B : Data Ω} {r : Scalar Ω}
    (ha : 2 * ‖B.2.2.1‖ + 1 < a) (h : ‖defect 0 B D r‖ ≤ ε) :
    2 * ⟪D.1,r⟫_ℝ ≤ a * (‖D.1‖^2 + ε^2) := by
  have hd' : -r = defect 0 B D r + (B.2.2.1 D.1 + D.2.2.1 B.1) := by
    simp only [defect,linearized,zero_smul,zero_sub]; abel
  have he := congrArg (fun w => ⟪D.1,w⟫_ℝ) hd'
  rw [inner_neg_right,inner_add_right,inner_add_right,cancel hd,add_zero] at he
  have hr := (norm_inner_le_norm (𝕜 := ℝ) D.1 (defect 0 B D r)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have hb := (norm_inner_le_norm (𝕜 := ℝ) D.1 (B.2.2.1 D.1)).trans
    (mul_le_mul_of_nonneg_left (B.2.2.1.le_opNorm _) (norm_nonneg _))
  rw [Real.norm_eq_abs,abs_le] at hr hb
  have ha' : 1 ≤ a := by linarith [norm_nonneg B.2.2.1]
  nlinarith only [he,hr.1,hb.1,sq_nonneg (‖D.1‖-ε),
    mul_le_mul_of_nonneg_right ha.le (sq_nonneg ‖D.1‖),
    mul_le_mul_of_nonneg_right ha' (sq_nonneg ε)]

def difference (P Q : Motion Ω) : Motion Ω where
  q t := P.q t - Q.q t
  r t := P.r t - Q.r t
  cont := P.cont.sub Q.cont
  slope := P.slope.sub Q.slope
  deriv t := (P.deriv t).sub (Q.deriv t)

theorem Approx.sub (hp : Approx dom Y s S P ε) (hq : Approx dom Y s S Q δ) :
    Approx dom Y s S (difference P Q) (ε+δ) := by
  intro t ht
  refine ⟨(valid dom).sub_mem (hp _ ht).1 (hq _ ht).1,?_⟩
  have he : defect 0 (Y.q t) ((difference P Q).q t) ((difference P Q).r t) =
      defect 0 (Y.q t) (P.q t) (P.r t) - defect 0 (Y.q t) (Q.q t) (Q.r t) := by
    simp only [difference,defect,linearized,Prod.fst_sub,Prod.snd_sub,map_sub,
      sub_apply,zero_smul]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans_lt (add_lt_add (hp _ ht).2 (hq _ ht).2)

theorem Approx.bound (hp : Approx dom Y s S P ε)
    (ha : BoundedBy Y 0 S a) (hs : s ∈ Icc (0:ℝ) S) :
    ‖(P.q S).1‖^2 ≤ Real.exp (a * (S-s)) * (‖(P.q s).1‖^2 + ε^2) := by
  let f (t : ℝ) := Real.exp (a * (S-t)) * (‖(P.q t).1‖^2 + ε^2)
  let g (t : ℝ) := Real.exp (a * (S-t)) *
    (2 * ⟪(P.q t).1,P.r t⟫_ℝ - a * (‖(P.q t).1‖^2 + ε^2))
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have h := ((((hasDerivAt_id' t).const_sub S).const_mul a).exp).mul
      ((P.deriv t).norm_sq.add_const (ε^2))
    convert h using 1
    dsimp [g]
    ring
  have hm : AntitoneOn f (Icc s S) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc s S)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    have hw := hp t (interior_subset ht)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (residual_bound hw.1 (ha t (Icc_subset_Icc_left hs.1 (interior_subset ht))) hw.2.le))
  have h := hm (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2
  simp only [f,sub_self,mul_zero,Real.exp_zero,one_mul] at h
  exact (le_add_of_nonneg_right (sq_nonneg ε)).trans h

theorem estimate (hp : Approx dom Y s S P ε) (hq : Approx dom Y s S Q δ)
    (ha : BoundedBy Y 0 S a) (hs : s ∈ Icc (0:ℝ) S) :
    dist (P.q S).1 (Q.q S).1 ^ 2 ≤ Real.exp (a * (S-s)) *
      (dist (P.q s).1 (Q.q s).1 ^ 2 + (ε+δ)^2) := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (hp.sub hq).bound ha hs

end Planar.Interior.WallEvolution
