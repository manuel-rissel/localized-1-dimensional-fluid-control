module
public import SingleControl.GuidedTransport
public import SingleControl.FrontDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounded error on the inlet collar can be absorbed into the spatial Lipschitz constant -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ E A : Set Plane} {b ν δ κ B M ε : ℝ} {F : ℝ → H Ω}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω} {f g : Plane → ℝ} {x u : Scalar Ω}
local notation "μ" => volume.restrict Ω

open Metric

variable {L C r α : ℝ} {V W : ℝ → Plane → Vec} {a : ℝ → Plane} {e : ℝ → ℝ}

theorem near_arc (ho : IsOpen Ω) (hd : NearDrift D W e 1 1) (hα : 0 ≤ α)
    (hC : 0 ≤ C) (hr : 0 < r) (hA : A.Nonempty)
    (hV : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Ω,
      ‖V t y - V t (a t)‖ ≤ L * ‖vector y - vector (a t)‖)
    (hW : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ y ∂μ,
      ‖W t y - V t y‖ ≤ C ∧ (r ≤ infDist y A → ‖W t y - V t y‖ ≤ α))
    (ha : ∀ t ∈ Icc (0:ℝ) 1, 2*r ≤ infDist (a t) A) :
    Along D a V (fun t => e t + α) (L + C/r) := by
  refine ⟨hd.1.add (memLp_const _),?_⟩
  filter_upwards [hd.2,ae_restrict_mem measurableSet_Icc] with t ht ht'
  obtain ⟨he,U,hU,hu⟩ := ht
  refine ⟨add_nonneg he hα,U,hU,?_⟩
  filter_upwards [hu,hW t ht',ae_restrict_mem ho.measurableSet] with y hy hy' hyΩ
  have hw : ‖W t y - V t y‖ ≤ α + C/r * ‖vector y - vector (a t)‖ := by
    by_cases hi : r ≤ infDist y A
    · exact (hy'.2 hi).trans (le_add_of_nonneg_right (by positivity))
    have hb : r ≤ dist y (a t) := by
      obtain ⟨w,hw,hyw⟩ := (infDist_lt_iff hA).mp (lt_of_not_ge hi)
      have h := (ha t ht').trans ((infDist_le_dist_of_mem hw).trans (dist_triangle (a t) y w))
      rw [dist_comm (a t) y] at h
      linarith only [h,hyw]
    have hb' := mul_le_mul_of_nonneg_left (hb.trans (spatial_distance _ _)) (div_nonneg hC hr.le)
    rw [div_mul_cancel₀ _ hr.ne'] at hb'
    exact hy'.1.trans (hb'.trans (le_add_of_nonneg_left hα))
  have h := (norm_sub_le_norm_sub_add_norm_sub (U y) (W t y) (V t (a t))).trans
    (add_le_add hy ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hw (hV t ht' y hyΩ))))
  exact h.trans_eq (by ring)

end SingleControl.Reversal
