module
public import SingleControl.WavePacketField
public import SingleControl.WavePacketSample
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complete target paths on the periodic lift -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open Set Filter Metric
open scoped ContDiff Topology NNReal

namespace Path

variable {X : ℝ × ℝ → ℝ × ℝ} {u v : ℝ → ℝ × ℝ} {a b s M : ℝ}

/-- Two integral curves can be compared on the compact union of their
images, where a single Lipschitz constant is available. -/
theorem unique (h : ContDiff ℝ ∞ X) (hs : s ∈ Ioo a b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (X (u t)) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (X (v t)) t)
    (he : u s = v s) : EqOn u v (Icc a b) := by
  have hu' : ContinuousOn u (Icc a b) := HasDerivAt.continuousOn hu
  have hv' : ContinuousOn v (Icc a b) := HasDerivAt.continuousOn hv
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv'
  let C := closedBall (0 : ℝ × ℝ) (max A B)
  obtain ⟨L,hL⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ℝ × ℝ) (max A B)) (isCompact_closedBall _ _)
  apply ODE_solution_unique_of_mem_Icc (v := fun _ => X) (s := fun _ => C)
    (fun _ _ => hL) hs hu' (fun t ht => hu t (Ioo_subset_Icc_self ht)) ?_ hv'
    (fun t ht => hv t (Ioo_subset_Icc_self ht)) ?_ he
  · exact fun t ht => mem_closedBall_zero_iff.mpr
      ((hA t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
  · exact fun t ht => mem_closedBall_zero_iff.mpr
      ((hB t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _))

/-- For any prescribed horizon use a Picard ball with radius equal to
the speed bound times the enlarged horizon. -/
theorem on_interval (h : ContDiff ℝ ∞ X) (hm : 0 ≤ M) (hb : ∀ z, ‖X z‖ ≤ M)
    (z : ℝ × ℝ) (T : ℝ) (hT : 0 < T) :
    ∃ u : ℝ → ℝ × ℝ, u 0 = z ∧ ∀ t ∈ Icc (-T) T, HasDerivAt u (X (u t)) t := by
  let L : ℝ≥0 := ⟨M,hm⟩
  let A : ℝ≥0 := ⟨M * (T+1),by positivity⟩
  let t₀ : Icc (-(T+1)) (T+1) := ⟨0,by constructor <;> linarith⟩
  obtain ⟨K,hK⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall z (A:ℝ)) (isCompact_closedBall _ _)
  have hp : IsPicardLindelof (fun _ => X) t₀ z A 0 L K := by
    apply IsPicardLindelof.of_time_independent (fun x _ => hb x) hK
    change M * max (T+1-0) (0 - -(T+1)) ≤ M*(T+1) - 0
    simp
  obtain ⟨u,h₀,hu⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,h₀,fun t ht => ?_⟩
  have h₁ : -(T+1) < t := by linarith [ht.1]
  have h₂ : t < T+1 := by linarith [ht.2]
  exact (hu t ⟨h₁.le,h₂.le⟩).hasDerivAt (Icc_mem_nhds h₁ h₂)

/-- Glue by uniqueness on overlaps. The time window centred at zero
can grow without bound in both directions. -/
theorem complete (h : ContDiff ℝ ∞ X) (hm : 0 ≤ M) (hb : ∀ z, ‖X z‖ ≤ M)
    (z : ℝ × ℝ) : ∃ u : ℝ → ℝ × ℝ, u 0 = z ∧ ∀ t, HasDerivAt u (X (u t)) t := by
  let T := fun s : ℝ => |s|+1
  have ht (s : ℝ) : 0 < T s := by unfold T; positivity
  have hs (s : ℝ) : s ∈ Ioo (-(T s)) (T s) := abs_lt.mp (by unfold T; linarith)
  choose w w₀ hw using fun s : ℝ => on_interval h hm hb z (T s) (ht s)
  let u (s : ℝ) := w s s
  refine ⟨u,w₀ 0,fun s => ?_⟩
  have he : u =ᶠ[𝓝 s] w s := by
    filter_upwards [isOpen_Ioo.mem_nhds (hs s)] with t hst
    let b := min (T s) (T t)
    have h₁ : 0 < b := lt_min (ht s) (ht t)
    have h₂ : t ∈ Icc (-b) b := abs_le.mp
      (le_min (abs_lt.mpr hst).le (abs_lt.mpr (hs t)).le)
    have hr : Icc (-b) b ⊆ Icc (-(T s)) (T s) :=
      Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have hl : Icc (-b) b ⊆ Icc (-(T t)) (T t) :=
      Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    exact unique h (show (0:ℝ) ∈ Ioo (-b) b from ⟨neg_lt_zero.mpr h₁,h₁⟩)
      (fun r h' => hw t r (hl h')) (fun r h' => hw s r (hr h'))
      ((w₀ t).trans (w₀ s).symm) h₂
  exact (hw s s (Ioo_subset_Icc_self (hs s))).congr_of_eventuallyEq he

theorem fixed (h : ContDiff ℝ ∞ X)
    (hu : ∀ t, HasDerivAt u (X (u t)) t) (hz : X (u s) = 0) : u 0 = u s := by
  have hb : 0 < |s|+1 := by positivity
  have hs : s ∈ Ioo (-(|s|+1)) (|s|+1) := abs_lt.mp (by linarith)
  have he (t : ℝ) : HasDerivAt (fun _ => u s) (X (u s)) t := by
    rw [hz]
    exact hasDerivAt_const _ _
  exact unique (v := fun _ => u s) h hs (fun t _ => hu t) (fun t _ => he t)
    rfl (show (0:ℝ) ∈ Icc (-(|s|+1)) (|s|+1) from ⟨neg_nonpos.mpr hb.le,hb.le⟩)

theorem travel (hu : ∀ t, HasDerivAt u (X (u t)) t) (hb : ∀ z, ‖X z‖ ≤ M) (s : ℝ) :
    ‖u s - u 0‖ ≤ M * |s| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => X (u t)) (fun t _ => (hu t).hasDerivWithinAt)
    (fun t _ => hb _) (mem_univ 0) (mem_univ s)
  rwa [sub_zero,Real.norm_eq_abs] at h

end Path

variable {H : Ham} {d R : ℝ}

/-- Vanishing on an open vertical neighbourhood annihilates both derivatives. -/
theorem field_off_band (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0)
    {z : ℝ × ℝ} (ho : z.2 < d ∨ R < z.2) : field H z = 0 := by
  have hx : (fun x => H x z.2) = fun _ : ℝ => (0:ℝ) := by
    funext x
    exact hz x _ (ho.imp le_of_lt le_of_lt)
  have hd : H z.1 =ᶠ[𝓝 z.2] fun _ => (0:ℝ) := by
    rcases ho with ho|ho
    · filter_upwards [gt_mem_nhds ho] with D hD
      exact hz _ _ (Or.inl hD.le)
    · filter_upwards [lt_mem_nhds ho] with D hD
      exact hz _ _ (Or.inr hD.le)
  simp [field,dd,dx,hd.deriv_eq,hx]

theorem field_bounded (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖field H z‖ ≤ M := by
  have ht := mul_pos two_pos Real.pi_pos
  have hk : IsCompact (Icc 0 (2 * Real.pi) ×ˢ Icc d R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn h.field_smooth.continuous.continuousOn
  refine ⟨|M|,abs_nonneg _,fun z => ?_⟩
  by_cases ho : z.2 < d ∨ R < z.2
  · rw [field_off_band hz ho,norm_zero]
    exact abs_nonneg _
  have hd : z.2 ∈ Icc d R := ⟨le_of_not_gt fun a => ho (.inl a),le_of_not_gt fun b => ho (.inr b)⟩
  have hp' : Function.Periodic (fun x => field H (x,z.2)) (2 * Real.pi) := by
    intro x
    have hD : Function.Periodic (dd H) (2 * Real.pi) := row_periodic hp 1
    simp only [field,hD x,dx_periodic h hp x]
  obtain ⟨x,hx,he⟩ := hp'.exists_mem_Ico ht z.1 0
  rw [zero_add] at hx
  have he' : field H z = field H (x,z.2) := he
  rw [he']
  exact (hM (x,z.2) ⟨Ico_subset_Icc_self hx,hd⟩).trans (le_abs_self M)

/-- A complete orbit for every real frozen multiplier. The speed constant
does not depend on that multiplier or on the initial point. The lower
barrier yields positive clearance for every initial depth above the wall. -/
theorem target_path (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    (_hd : 0 < d) (_hr : d < R) (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : ℝ) (z : ℝ × ℝ), ∃ u : ℝ → ℝ × ℝ, u 0 = z ∧
      (∀ s, HasDerivAt u (c • field H (u s)) s) ∧ (∀ s, min d z.2 ≤ (u s).2) ∧
      (∀ s, ‖u s‖ ≤ ‖z‖ + |s| * |c| * M) := by
  obtain ⟨M,hM,hb⟩ := field_bounded h hp hz
  refine ⟨M,hM,fun c z => ?_⟩
  let X := fun y => c • field H y
  have hx : ContDiff ℝ ∞ X := (contDiff_const (c := c)).smul h.field_smooth
  have hX (y) : ‖X y‖ ≤ |c| * M := by
    rw [show X y = c • field H y from rfl,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  obtain ⟨u,h₀,hu⟩ := Path.complete hx (mul_nonneg (abs_nonneg c) hM) hX z
  refine ⟨u,h₀,hu,fun s => ?_,fun s => ?_⟩
  · by_cases he : (u s).2 < d
    · have hv : X (u s) = 0 := by simp only [X,field_off_band hz (Or.inl he),smul_zero]
      have h₁ := (Path.fixed hx hu hv).symm.trans h₀
      rw [h₁]
      exact min_le_right _ _
    exact (min_le_left _ _).trans (le_of_not_gt he)
  · have hm := Path.travel hu hX s
    rw [h₀] at hm
    exact (norm_le_norm_sub_add _ z).trans ((add_le_add_left hm _).trans_eq (by ring))

end SingleControl.WavePacket
