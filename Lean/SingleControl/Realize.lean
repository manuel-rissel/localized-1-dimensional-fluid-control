module
public import SingleControl.FieldTube
import Mathlib.Tactic.Positivity

/-! # Realizing smooth flows by finite words -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter Metric Real
open scoped Topology ContDiff

variable {K C U D : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)
    {A : Fields} {u : Plane → ℝ → Plane} {V : Plane → Plane}
    {s L δ R M N r T ε : ℝ}

theorem small_budget (hT : 0 ≤ T) (L : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, ∀ᶠ n : ℕ in atTop,
      budget L ((mesh T n)^2) (δ+B*mesh T n) n < r := by
  have h : Tendsto (fun δ : ℝ => T * δ * exp (T*L)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0:ℝ))) (s := Ioi (0:ℝ))).const_mul T).mul_const (exp (T*L))
  obtain ⟨δ,hδ,hb⟩ := (eventually_mem_nhdsWithin.and (h.eventually (gt_mem_nhds hr))).exists
  refine ⟨δ,hδ,fun B => ?_⟩
  have ht : Tendsto (fun n => T*(δ+B*mesh T n)*exp (T*L)) atTop
      (𝓝 (T*δ*exp (T*L))) := by
    simpa using ((((mesh_small T).const_mul B).const_add δ).const_mul T).mul_const (exp (T*L))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hb)] with n hn ht'
  rwa [budget,mesh_end hT hn]

def Approximates (A : Fields) (U : Set Plane) (ho : IsOpen U) (W : Plane → Plane) :=
  ∀ D : Set Plane, IsCompact D → D ⊆ U → ∀ δ : ℝ, 0 < δ →
    ∃ V ∈ generated A U ho, ∀ x ∈ D, dist (W x) (V x) ≤ δ

def ApproximatesOn (A : Fields) (U : Set Plane) (ho : IsOpen U)
    (W : Set Plane) (Z : Plane → Plane) :=
  ∀ D : Set Plane, IsCompact D → D ⊆ U ∩ W → ∀ δ : ℝ, 0 < δ →
    ∃ V ∈ generated A U ho, ∀ x ∈ D, dist (Z x) (V x) ≤ δ

theorem realize_in (ho : IsOpen U) {W : Set Plane} (hw : IsClosed W)
    (hW : ∀ f, Moves A U C f → MapsTo f C W) (ha : ApproximatesOn A U ho W g.Z)
    (hc : IsCompact C) (hT : 0 ≤ T) (hs : ∀ x ∈ C, ∀ t ∈ Icc 0 T, g.Φ t x ∈ U)
    (he : 0 < ε) :
    ∃ f, Moves A U C f ∧ ∀ x ∈ C, dist (f x) (g.Φ T x) < ε := by
  let P := joint g '' (Icc 0 T ×ˢ C)
  have hp : IsCompact P := (isCompact_Icc.prod hc).image g.joint.continuous
  have hi : P ⊆ U := by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact hs x hx t ht
  obtain ⟨r,hr,hD⟩ := hp.exists_cthickening_subset_open ho hi
  let D := tube g C T r
  have hd : IsCompact D := hp.cthickening
  obtain ⟨R,hR⟩ := hd.exists_bound_of_continuousOn continuous_id.continuousOn
  have hball : D ⊆ closedBall (0:Plane) R := fun x hx => by
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := g.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:Plane) R) (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,hb⟩ := small_budget hT L (lt_min hr he)
  obtain ⟨V,hv,ha'⟩ := ha (D ∩ W) (hd.inter_right hw) (fun _ hx => ⟨hD hx.1,hx.2⟩) δ hδ
  obtain ⟨u,M,hu,hm,hc'⟩ := local_word ho hv R
  obtain ⟨N,hn,hg⟩ := target g (isCompact_closedBall (0:Plane) R)
  obtain ⟨n,hpos,hsmall,hstep,hbound⟩ := ((eventually_gt_atTop 0).and
    (((mesh_small T).eventually (gt_mem_nhds zero_lt_one)).and
      (((mesh_small T).eventually (hu D hd hD)).and (hb (N+M))))).exists
  obtain ⟨hbr,hbe⟩ := lt_min_iff.mp hbound
  have ht := mesh_end hT hpos
  have h := tube_track_in g hW (Subset.refl D) hD hr.le hball hc' hg
    (fun x hx y hy => hL.dist_le_mul x (hball hx) y (hball hy))
    (fun x hx hxw => ha' x ⟨hx,hxw⟩) hstep L.coe_nonneg hδ.le hm hn ⟨sqrt_nonneg _,hsmall.le⟩ ht hbr.le n le_rfl
  refine ⟨_,h.1,fun x hx => ?_⟩
  have hj := (h.2 x hx).trans_lt hbe
  rwa [ht,dist_comm] at hj

theorem realize (ho : IsOpen U) (ha : Approximates A U ho g.Z)
    (hc : IsCompact C) (hT : 0 ≤ T) (hs : ∀ x ∈ C, ∀ t ∈ Icc 0 T, g.Φ t x ∈ U)
    (he : 0 < ε) :
    ∃ f, Moves A U C f ∧ ∀ x ∈ C, dist (f x) (g.Φ T x) < ε := by
  exact realize_in g ho isClosed_univ (fun _ _ _ _ => mem_univ _)
    (fun D hD hU => ha D hD (hU.trans inter_subset_left)) hc hT hs he

end SingleControl.Bracket
