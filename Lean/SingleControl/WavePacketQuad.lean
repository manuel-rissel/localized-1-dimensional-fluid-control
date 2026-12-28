module
public import SingleControl.WavePacketQuadJet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realizing a Lie bracket by signed scripts on common balls -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word
open Set Filter Metric
open scoped ContDiff Topology

variable {S : Set VF} {X Y : VF}

theorem Run.last {C : Set E} {W : Script} {x y : E} (h : Run S C W x y) : y ∈ C := by
  induction h with
  | nil hx => exact hx
  | leg _ _ _ _ hc => exact hc _ (right_mem_Icc.mpr zero_le_one)
  | append _ _ _ ih => exact ih

/-- A common script tracks a comparison map with error o(s²) and every
partial leg lies in the prescribed ball about the original input. -/
def Tracks (S : Set VF) (F : ℝ → VF) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∃ W : Script, ∀ x : E, ‖x‖ ≤ R → ∃ y : E,
      Run S (ball x ε) W x y ∧ dist y (F s x) ≤ ε*s^2

theorem Second.tracks (h : Second S X) : Tracks S (quad X) := h

/-- The second comparison is applied at a perturbed input. A single
Lipschitz bound on a slightly larger ball suffices for all small times. -/
theorem Tracks.then_quad {F : ℝ → VF} (hf : Tracks S F)
    (hy : ContDiff ℝ ∞ Y) (h : Second S Y) :
    Tracks S (fun s x => quad Y s (F s x)) := by
  intro R hR ε hε
  let C := closedBall (0:E) (R+1)
  have hc : IsCompact (Icc (0:ℝ) 1 ×ˢ C) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hv : Convex ℝ (Icc (0:ℝ) 1 ×ˢ C) := (convex_Icc _ _).prod (convex_closedBall _ _)
  obtain ⟨L,hL⟩ := (quad_smooth hy).contDiffOn.exists_lipschitzOnWith (by simp) hv hc
  let r := min ε 1 / ((L:ℝ)+2)
  have hr : 0 < r := by unfold r; positivity
  have heq : ((L:ℝ)+2) * r = min ε 1 := mul_div_cancel₀ _ (by positivity)
  have h₀ := mul_nonneg L.coe_nonneg hr.le
  have hrε : 2*r ≤ ε := by linarith [min_le_left ε (1:ℝ)]
  have hr1 : 2*r ≤ 1 := by linarith [min_le_right ε (1:ℝ)]
  have hcoef : (1 + (L:ℝ))*r ≤ ε := by linarith [min_le_left ε (1:ℝ)]
  filter_upwards [hf R hR r hr,h (R+1) (by positivity) r hr,Ioo_mem_nhdsGT zero_lt_one]
    with s hs ht hi
  obtain ⟨W,hW⟩ := hs
  obtain ⟨V,hV⟩ := ht
  refine ⟨W++V,fun x hx => ?_⟩
  obtain ⟨y,hy',ey⟩ := hW x hx
  have hxy := mem_ball.mp hy'.last
  have hys : ‖y‖ ≤ r + R := by
    rw [← dist_zero_right]
    exact (dist_triangle _ x _).trans (add_le_add hxy.le (by rwa [dist_zero_right]))
  have hyt : ‖y‖ ≤ R+1 := by linarith
  have hsm : s^2 ≤ 1 := pow_le_one₀ hi.1.le hi.2.le
  have hF : ‖F s x‖ ≤ R+1 := by
    rw [← dist_zero_right]
    apply (dist_triangle _ y _).trans
    rw [dist_comm _ y,dist_zero_right]
    have hyF := ey.trans (mul_le_of_le_one_right hr.le hsm)
    linarith
  obtain ⟨z,hz,ez⟩ := hV y hyt
  have hi' := Ioo_subset_Icc_self hi
  have hl := hL.dist_le_mul (s,y) ⟨hi',mem_closedBall_zero_iff.mpr hyt⟩
    (s,F s x) ⟨hi',mem_closedBall_zero_iff.mpr hF⟩
  rw [Prod.dist_eq (x := (s,y)),dist_self,max_eq_right dist_nonneg] at hl
  refine ⟨z,(hy'.mono (ball_subset_ball (by linarith : r ≤ ε))).append (hz.mono ?_),?_⟩
  · intro w hw
    exact mem_ball.mpr ((dist_triangle w y x).trans_lt (by linarith [mem_ball.mp hw]))
  · apply (dist_triangle z (quad Y s y) (quad Y s (F s x))).trans
    apply (add_le_add ez (hl.trans (mul_le_mul_of_nonneg_left ey L.coe_nonneg))).trans
    calc
      _ = ((1+(L:ℝ))*r)*s^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)

theorem tracks_four (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    (h : Second S X) (k : Second S Y) (h' : Second S (-X)) (k' : Second S (-Y)) :
    Tracks S (four X Y) :=
  ((h.tracks.then_quad hy k).then_quad hx.neg h').then_quad hy.neg k'

theorem sqrt_right : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (Real.continuous_sqrt.continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.sqrt_pos.mpr ht

theorem bracket_step (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    (h : Second S X) (k : Second S Y) (h' : Second S (-X)) (k' : Second S (-Y)) :
    Step S (VectorField.lieBracket ℝ X Y) := by
  intro R hR ε hε
  have he := half_pos hε
  obtain ⟨M,hM,hm⟩ := four_cubic hx hy (isCompact_closedBall (0:E) R)
  have ht : Tendsto (fun s : ℝ => M * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0))).const_mul M)
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ W : Script, ∀ x : E, ‖x‖ ≤ R → ∃ y : E,
      Run S (ball x ε) W x y ∧ dist y (x + s^2 • VectorField.lieBracket ℝ X Y x) ≤ ε*s^2 := by
    filter_upwards [tracks_four hx hy h k h' k' R hR _ he, Ioo_mem_nhdsGT zero_lt_one,
      ht.eventually (gt_mem_nhds he)] with s hs hi hb
    obtain ⟨W,hW⟩ := hs
    refine ⟨W,fun x hxr => ?_⟩
    obtain ⟨y,hy',ey⟩ := hW x hxr
    refine ⟨y,hy'.mono (ball_subset_ball (half_le_self hε.le)),?_⟩
    apply (dist_triangle y (four X Y s x) _).trans
    rw [dist_eq_norm (four X Y s x)]
    apply (add_le_add ey (hm x (mem_closedBall_zero_iff.mpr hxr) s (Ioo_subset_Icc_self hi))).trans
    change M*s < ε/2 at hb
    calc
      _ = (ε/2 + M*s)*s^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  filter_upwards [sqrt_right.eventually hsmall,Ioo_mem_nhdsGT zero_lt_one] with t ht' hi
  simpa only [Real.sq_sqrt hi.1.le] using ht'

/-- The sign and size of the requested bracket are carried by the first
field. All four scripts are chosen uniformly for the original ball. -/
theorem realizes_bracket (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    (h : ∀ a : ℝ, Second S (a • X)) (k : ∀ a : ℝ, Second S (a • Y)) :
    Realizes S (VectorField.lieBracket ℝ X Y) := by
  intro a
  have he : a • VectorField.lieBracket ℝ X Y = VectorField.lieBracket ℝ (a • X) Y :=
    funext fun x => (VectorField.lieBracket_const_smul_left (hx.differentiable (by simp) x)).symm
  rw [he]
  exact bracket_step (contDiff_const.smul hx) hy (h a) (by simpa using k 1)
    (by simpa using h (-a)) (by simpa using k (-1))

end SingleControl.WavePacket.Word
