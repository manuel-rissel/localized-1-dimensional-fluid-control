module

public import Planar.WallData.Solution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # A single positive unit-speed circuit of the wall -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open Planar.ArcControl
variable {x : Plane} {f g q : Plane → ℝ}

open Metric

/-- The arclength coordinate covers the wall exactly once on [0,L). -/
structure Wall (dom : Domain Ω Γ) where
  w : WallMotion dom
  x : Plane
  start : x ∈ frontier Ω
  L : ℝ
  positive : 0 < L
  back : w.path x L = x
  least : ∀ t, 0 < t → w.path x t = x → L ≤ t

theorem wall_exists (dom : Domain Ω Γ) : Nonempty (Wall dom) := by
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  obtain ⟨x,hx⟩ := wall_nonempty dom
  obtain ⟨k,hk,_,_,hi⟩ := w.coordinate hx
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp hi
  have hlo (t : ℝ) (ht : 0 < t) (he : w.path x t = x) : δ ≤ t := by
    by_contra! h
    have hm : t ∈ ball (0:ℝ) δ := by simpa [Real.dist_eq,abs_of_pos ht] using h
    have hh := hb t hm
    rw [he,hk] at hh
    exact ht.ne hh
  obtain ⟨t,ht,he⟩ := w.reaches_after (connected dom) hx hx δ
  have hc : IsCompact (Icc δ t ∩ {r | w.path x r = x}) :=
    isCompact_Icc.inter_right (isClosed_eq (w.path_smooth x).continuous continuous_const)
  obtain ⟨L,hl⟩ := hc.exists_isLeast ⟨t,⟨ht.le,le_rfl⟩,he⟩
  refine ⟨w,x,hx,L,hδ.trans_le hl.1.1.1,hl.1.2,fun r hr her => ?_⟩
  rcases le_total r t with h|h
  · exact hl.2 ⟨⟨hlo r hr her,h⟩,her⟩
  · exact hl.1.1.2.trans h

namespace Wall
variable (c : Wall dom)
def path := c.w.path c.x

theorem smooth : ContDiff ℝ ∞ c.path := c.w.path_smooth c.x

theorem periodic : Function.Periodic c.path c.L := by
  intro s
  unfold path
  rw [c.w.path_add,c.back]

theorem mem (t : ℝ) : c.path t ∈ frontier Ω := c.w.on_wall c.start t

theorem oriented (t : ℝ) :
    vector (deriv c.path t) = turn (WallDepth.wallNormal dom (c.path t)) :=
  (c.w.oriented c.start t).trans (congrArg turn (c.w.wall _ (c.mem t)).2)

theorem unit_speed (t : ℝ) : ‖vector (deriv c.path t)‖ = 1 := by
  rw [path,c.w.oriented c.start t,Arc.turn_norm]
  exact c.w.normal (c.mem t)

theorem congr {s t : ℝ} (he : c.path s = c.path t) :
    ∃ n : ℤ, s = t + n • c.L := by
  let n := ⌊(s-t)/c.L⌋
  have hr : c.path (s-t) = c.x := by
    change c.w.path c.x s = c.w.path c.x t at he
    unfold path
    rw [sub_eq_neg_add,c.w.path_add,he,← c.w.path_add,neg_add_cancel,c.w.path_zero]
  have h : c.path (s-t-n • c.L) = c.x := ((c.periodic.zsmul n).sub_eq _).trans hr
  have h₀ : 0 ≤ s-t-n • c.L := by
    rw [zsmul_eq_mul]
    exact Int.sub_floor_div_mul_nonneg _ c.positive
  have h₁ : s-t-n • c.L < c.L := by
    rw [zsmul_eq_mul]
    exact Int.sub_floor_div_mul_lt _ c.positive
  refine ⟨n,?_⟩
  exact sub_eq_zero.mp (by linarith [h₀.eq_of_not_lt fun hl => h₁.not_ge (c.least _ hl h)])

theorem covers (hx : x ∈ frontier Ω) :
    ∃ t ∈ Ico 0 c.L, c.path t = x := by
  obtain ⟨s,hs⟩ := c.w.transitive (connected dom) c.start hx
  refine ⟨s-⌊s/c.L⌋ • c.L,?_,((c.periodic.zsmul _).sub_eq s).trans hs⟩
  rw [zsmul_eq_mul]
  exact ⟨Int.sub_floor_div_mul_nonneg _ c.positive,Int.sub_floor_div_mul_lt _ c.positive⟩

theorem injOn : InjOn c.path (Ico 0 c.L) := by
  intro s hs t ht he
  have h (a b : ℝ) (ha : a ∈ Ico 0 c.L) (hb : b ∈ Ico 0 c.L)
      (hab : c.path a = c.path b) : a ≤ b := by
    by_contra! h
    have hr : c.w.path c.x (a-b) = c.x := by
      unfold path at hab
      rw [sub_eq_neg_add,c.w.path_add,hab,← c.w.path_add,neg_add_cancel,c.w.path_zero]
    linarith [c.least _ (sub_pos.mpr h) hr,ha.2,hb.1]
  exact le_antisymm (h s t hs ht he) (h t s ht hs he.symm)
end Wall

end Planar.WallData
