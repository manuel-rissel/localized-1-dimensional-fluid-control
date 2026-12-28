module

public import Planar.InletProof.Transversality

/-! # Boundary values from continuous representatives on lines -/

@[expose] public noncomputable section
namespace Planar.Comparison
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Metric Planar.InletProof

theorem frequent {a : ℝ} {p q : ℝ → Prop} (hp : ∀ᵐ t : ℝ, p t)
    (hq : ∀ᶠ t in 𝓝 a, q t) : ∃ t, p t ∧ q t := by
  obtain ⟨U,hU,ho,ha⟩ := _root_.mem_nhds_iff.mp hq
  obtain ⟨t,ht,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_pos volume ⟨a,ha⟩).ne' (ae_restrict_of_ae hp)
  exact ⟨t,h,hU ht⟩

/-- A continuous representative on a line cannot jump across a gap
in its range, even when the restriction is only known almost everywhere. -/
theorem gap {v : ℝ → ℝ} {d : ℝ} {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    (hd : 0 < d) (hv : Continuous v)
    (h : ∀ᵐ y : ℝ, y ∈ I → v y = 0 ∨ d ≤ |v y|) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (ha' : v a = 0) (hb' : d ≤ |v b|) : False := by
  have hh : d/2 ∈ Icc |v a| |v b| :=
    ⟨by rw [ha',abs_zero]; positivity,(half_lt_self hd).le.trans hb'⟩
  obtain ⟨z,hz,he⟩ := hc.intermediate_value ha hb hv.abs.continuousOn hh
  have hu : ∀ᶠ y in 𝓝 z, y ∈ I ∧ |v y| ∈ Ioo 0 d :=
    (ho.eventually_mem hz).and (hv.abs.continuousAt.eventually
      (isOpen_Ioo.eventually_mem (by rw [he]; exact ⟨half_pos hd,half_lt_self hd⟩)))
  obtain ⟨t,ht,hi,hl,hr⟩ := frequent h hu
  exact (ht hi).elim (fun h => hl.ne (by rw [h,abs_zero])) hr.not_ge

/-- Select two points on the coordinate line through the wall, one
inside the domain and one strictly outside. -/
theorem two_sides {f : ℝ → ℝ} {y R : ℝ} (hy : f y = 0)
    (h : map f (𝓝 y) = 𝓝 (f y)) (hR : 0 < R) :
    (∃ t ∈ ball y R, f t < 0) ∧ (∃ t ∈ ball y R, 0 < f t) := by
  have hi : f '' ball y R ∈ 𝓝 (0:ℝ) := by
    rw [← hy,← h]
    exact image_mem_map (ball_mem_nhds _ hR)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hi
  obtain ⟨a,ha,ha'⟩ := hsub (show -(ε/2) ∈ ball (0:ℝ) ε by
    rw [mem_ball,dist_zero_right,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ ε/2)]
    exact half_lt_self hε)
  obtain ⟨b,hb,hb'⟩ := hsub (show ε/2 ∈ ball (0:ℝ) ε by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg (by positivity : 0 ≤ ε/2)]
    exact half_lt_self hε)
  exact ⟨⟨a,ha,ha'.trans_lt (neg_lt_zero.mpr (half_pos hε))⟩,
    ⟨b,hb,by rw [hb']; exact half_pos hε⟩⟩

/-- A zero-extended Sobolev function cannot stay away from zero on the
whole fluid side of a smooth wall. Here the second axis is transverse. -/
theorem slice_contradiction {u ρ : Plane → ℝ} {z : Plane} {d : ℝ}
    (hl : LineContinuous u) (hc : Continuous ρ) (hz : ρ z = 0) (hd : 0 < d)
    (hm : map (fun t => ρ (z.1,t)) (𝓝 z.2) = 𝓝 (ρ z))
    {R : ℝ} (hR : 0 < R)
    (hu : ∀ᵐ p : Plane, p ∈ ball z R →
      (ρ p < 0 → d ≤ |u p|) ∧ (0 ≤ ρ p → u p = 0)) : False := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := two_sides (f := fun t => ρ (z.1,t)) hz hm hR
  have hgood : ∀ᶠ x in 𝓝 z.1, x ∈ ball z.1 R ∧ ρ (x,a) < 0 ∧ 0 < ρ (x,b) :=
    (isOpen_ball.eventually_mem (mem_ball_self hR)).and
      ((((hc.comp (continuous_id.prodMk continuous_const)).continuousAt).eventually
        (gt_mem_nhds ha')).and
        (((hc.comp (continuous_id.prodMk continuous_const)).continuousAt).eventually
          (lt_mem_nhds hb')))
  obtain ⟨x,⟨⟨v,hv,he⟩,h⟩,hx,h₁,h₂⟩ := frequent
    (hl.and (Measure.ae_ae_of_ae_prod hu)) hgood
  have h' : ∀ᵐ t : ℝ, t ∈ ball z.2 R →
      (ρ (x,t) < 0 → d ≤ |v t|) ∧ (0 ≤ ρ (x,t) → v t = 0) := by
    filter_upwards [h,he] with t ht he'
    intro ht'
    rw [he']
    exact ht (by rw [mem_ball,Prod.dist_eq]; exact max_lt hx ht')
  have hf : Continuous (fun t => ρ (x,t)) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨i,hi,hi',hi''⟩ := frequent h' ((isOpen_ball.eventually_mem ha).and
    (hf.continuousAt.eventually (gt_mem_nhds h₁)))
  obtain ⟨j,hj,hj',hj''⟩ := frequent h' ((isOpen_ball.eventually_mem hb).and
    (hf.continuousAt.eventually (lt_mem_nhds h₂)))
  refine gap isOpen_ball (convex_ball _ _).isPreconnected hd hv ?_ hj' hi'
    ((hj hj').2 hj''.le) ((hi hi').1 hi'')
  filter_upwards [h'] with t ht
  intro hmem
  exact (lt_or_ge (ρ (x,t)) 0).elim (fun h => Or.inr ((ht hmem).1 h))
    (fun h => Or.inl ((ht hmem).2 h))

end Planar.Comparison
