module
public import SingleControl.WavePacketWord
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elementary signed legs and addition of small steps

All estimates are uniform on the entire ball of initial states. We use
an open interval of existence so that the endpoints of a reparametrized
leg have ordinary two-sided derivatives.
-/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word

open Set Filter Metric
open scoped Topology ContDiff NNReal

variable {S : Set VF} {X Y : VF} {R ε s : ℝ}

theorem flow_box (h : ContDiff ℝ ∞ X) (hr : 0 < R) :
    ∃ b : ℝ, 0 < b ∧ ∃ u : E × ℝ → E,
      ContinuousOn u (closedBall 0 R ×ˢ Icc (-b) b) ∧
      ∀ x ∈ closedBall (0:E) R, u (x,0) = x ∧
        ∀ t ∈ Ioo (-b) b, HasDerivAt (fun r => u (x,r)) (X (u (x,t))) t := by
  let a : ℝ≥0 := ⟨R+1,by positivity⟩
  let r : ℝ≥0 := ⟨R,hr.le⟩
  have hc := isCompact_closedBall (0 : E) (a : ℝ)
  obtain ⟨K,hK⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall _ _) hc
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn h.continuous.continuousOn
  have hl : 0 < |L|+1 := by positivity
  let M : ℝ≥0 := ⟨|L|+1,hl.le⟩
  let b := (|L|+1)⁻¹
  have hb : 0 < b := inv_pos.mpr hl
  let t₀ : Icc (-b) b := ⟨0, neg_nonpos.mpr hb.le, hb.le⟩
  have hPL : IsPicardLindelof (fun _ => X) t₀ 0 a r M K := by
    refine IsPicardLindelof.of_time_independent (fun x hx =>
      (hL x hx).trans ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))) hK ?_
    change (|L|+1) * max (b - 0) (0 - -b) ≤ R + 1 - R
    rw [sub_zero, zero_sub, neg_neg, max_self, mul_inv_cancel₀ hl.ne']
    exact le_of_eq (by ring)
  obtain ⟨u,hu,hc'⟩ := hPL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨b,hb,u,hc',fun x hx => ⟨(hu x hx).1,fun t ht => ?_⟩⟩
  exact ((hu x hx).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Compare the integral curve with the affine path by differentiating
their difference. -/
theorem flow_euler {u : ℝ → E} {x : E} (hs : 0 ≤ s) (h₀ : u 0 = x)
    (hu : ∀ t ∈ Icc 0 s, HasDerivAt u (X (u t)) t)
    (hc : ∀ t ∈ Icc 0 s, dist (X (u t)) (X x) < ε) :
    dist (u s) (x + s • X x) ≤ ε * s := by
  let v (t : ℝ) := u t - t • X x
  have hd (t) (ht : t ∈ Icc 0 s) :
      HasDerivWithinAt v (X (u t) - X x) (Icc 0 s) t := by
    have h := (hu t ht).fun_sub ((hasDerivAt_id' t).smul_const (X x))
    rw [one_smul] at h
    exact h.hasDerivWithinAt
  have hb (t) (ht : t ∈ Icc 0 s) : ‖X (u t) - X x‖ ≤ ε :=
    (dist_eq_norm _ _).symm.trans_le (hc t ht).le
  have h := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  rw [dist_eq_norm, add_comm x, ← sub_sub]
  simpa [v,h₀,Real.norm_eq_abs,abs_of_nonneg hs] using h

/-- One signed time suffices for the entire ball, including all partial
excursions of the elementary flow. -/
theorem realizes_leaf (h : ContDiff ℝ ∞ X) (hx : X ∈ S) : Realizes S X := by
  intro a R hr ε he
  let F : VF := a • X
  have hF : ContDiff ℝ ∞ F := contDiff_const.smul h
  obtain ⟨b,hb,u,hc,hu⟩ := flow_box hF hr
  let C := closedBall (0 : E) R ×ˢ Icc (-b) b
  let q (p : E × ℝ) := (u p,F (u p))
  have hq : ContinuousOn q C := hc.prodMk (hF.continuous.comp_continuousOn hc)
  obtain ⟨δ,hd,hδ⟩ := uniformContinuousOn_iff.mp
    (((isCompact_closedBall (0:E) R).prod isCompact_Icc).uniformContinuousOn_of_continuous hq)
    ε he
  filter_upwards [Ioo_mem_nhdsGT (lt_min hb hd)] with s hs
  obtain ⟨hsb,hsd⟩ := lt_min_iff.mp hs.2
  refine ⟨[(X,s*a)],fun x hxr => ?_⟩
  have hx' := mem_closedBall_zero_iff.mpr hxr
  obtain ⟨h₀,hd'⟩ := hu x hx'
  have hI (t : ℝ) (ht : t ∈ Icc 0 s) : t ∈ Ioo (-b) b :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hb) ht.1,ht.2.trans_lt hsb⟩
  have near (t : ℝ) (ht : t ∈ Icc 0 s) :
      dist (u (x,t)) x < ε ∧ dist (F (u (x,t))) (F x) < ε := by
    have hz : (x,(0:ℝ)) ∈ C := ⟨hx', neg_nonpos.mpr hb.le, hb.le⟩
    have hd₀ : dist (x,t) (x,(0:ℝ)) < δ := by
      rw [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ⟨hd,ht.2.trans_lt hsd⟩
    have h' := hδ (x,t) ⟨hx',Ioo_subset_Icc_self (hI t ht)⟩ _ hz hd₀
    simpa only [q,Prod.dist_eq,max_lt_iff,h₀] using h'
  let v (t : ℝ) := u (x,t*s)
  have hts (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t*s ∈ Icc 0 s :=
    ⟨mul_nonneg ht.1 hs.1.le, mul_le_of_le_one_left hs.1.le ht.2⟩
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt v ((s*a) • X (v t)) t := by
    have h' := (hd' _ (hI _ (hts t ht))).scomp t ((hasDerivAt_id' t).mul_const s)
    rw [one_mul] at h'
    rw [mul_smul]
    exact h'
  have hr' := Run.leg hx (s*a) v hv (C := ball x ε) (fun t ht => (near _ (hts t ht)).1)
  rw [show v 0 = x by simp [v,h₀], show v 1 = u (x,s) by simp [v]] at hr'
  exact ⟨_,hr',flow_euler (X := F) (u := fun r => u (x,r)) hs.1.le h₀
    (fun t ht => hd' _ (hI t ht)) (fun t ht => (near t ht).2)⟩

theorem Run.target_mem {C : Set E} {W : Script} {x y : E} (h : Run S C W x y) :
    y ∈ C := by
  induction h with
  | nil h => exact h
  | leg _ _ _ _ hc => exact hc 1 (right_mem_Icc.mpr zero_le_one)
  | append _ _ _ ih => exact ih

/-- The second script is run from the endpoint of the first. Uniform
continuity of the second field controls the displacement of its base point. -/
theorem Step.add (h : Step S X) (k : Step S Y) (hy : Continuous Y) : Step S (X+Y) := by
  intro R hr ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,hδ⟩ := uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) (R + 1)).uniformContinuousOn_of_continuous hy.continuousOn)
    (ε/3) hp
  let η := min (min (ε/3) 1) δ
  have hη : 0 < η := lt_min (lt_min hp zero_lt_one) hd
  have hηe : η ≤ ε/3 := (min_le_left _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [h R hr η hη,k (R+1) (by positivity) (ε/3) hp,self_mem_nhdsWithin]
    with s hs ht hs'
  have hs₀ : 0 < s := hs'
  obtain ⟨A,hA⟩ := hs
  obtain ⟨B,hB⟩ := ht
  refine ⟨A ++ B,fun x hx => ?_⟩
  obtain ⟨y,hxy,hy'⟩ := hA x hx
  have hdist : dist y x < η := hxy.target_mem
  have hyR : ‖y‖ ≤ R+1 := by
    rw [← dist_zero_right]
    apply (dist_triangle y x 0).trans
    rw [dist_zero_right]
    linarith
  obtain ⟨z,hyz,hz⟩ := hB y hyR
  have hdY : dist (Y y) (Y x) < ε/3 :=
    hδ y (mem_closedBall_zero_iff.mpr hyR) x (mem_closedBall_zero_iff.mpr (by linarith))
      (hdist.trans_le (min_le_right _ _))
  have hA' : ball x η ⊆ ball x ε := ball_subset_ball (by linarith)
  have hB' : ball y (ε/3) ⊆ ball x ε := by
    intro u hu
    rw [mem_ball] at hu ⊢
    exact (dist_triangle u y x).trans_lt (by linarith)
  refine ⟨z,(hxy.mono hA').append (hyz.mono hB'),?_⟩
  rw [Pi.add_apply,smul_add,← add_assoc]
  apply (dist_triangle z (y+s • Y y) _).trans
  apply (add_le_add hz (dist_add_add_le _ _ _ _)).trans
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hs₀]
  have h₁ := hy'.trans (mul_le_mul_of_nonneg_right hηe hs₀.le)
  have h₂ := mul_le_mul_of_nonneg_left hdY.le hs₀.le
  linarith

theorem realizes_add (_hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    (h : Realizes S X) (k : Realizes S Y) : Realizes S (X+Y) := by
  intro a
  rw [smul_add]
  exact (h a).add (k a) (continuous_const.smul hy.continuous)

end SingleControl.WavePacket.Word
