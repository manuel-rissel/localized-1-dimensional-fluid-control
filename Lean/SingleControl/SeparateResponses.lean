module
public import SingleControl.SeparateDirichlet
public import SingleControl.SeparateHopf
public import FlowAnalysis.CompactLaplacianIntegration

/-! # Wall responses from the positive Dirichlet probes -/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Inlet SingleControl.Inlet.Band SingleControl.Rigidity
open FlowAnalysis.PlanarHarmonic
open FlowAnalysis.CompactLaplacianIntegration (coordinateLaplacian_contDiff)
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Set ℝ}
    {a b d s : ℝ} (dom : Domain Ω Γ)

theorem harmonic_wall {g : Switched.Stream} (hg : g.Harmonic Ω)
    {x : Plane} (hx : x ∈ frontier Ω) : coordinateLaplacian g.ψ x = 0 := by
  have he : EqOn (coordinateLaplacian g.ψ) 0 Ω := by
    intro y hy
    simp only [coordinateLaplacian,iteratedFDeriv_two_apply]
    exact hg _ hy
  exact he.closure (coordinateLaplacian_contDiff g.smooth).continuous continuous_const hx.1

theorem level_values (p : Densities c) (q : Level I) (z : ℝ) (hz : z ∈ Ioo 0 c.L) :
    streams dom p q (c.ξ z) = q.data p z := (q.lift_spec dom p).2.1 z hz

theorem level_wall (p : Densities c) (q : Level I) (x : Plane) (hx : x ∈ frontier Ω) :
    0 ≤ streams dom p q x := by
  by_cases h : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨z,hz,rfl⟩ := h
    rw [level_values dom p q z hz]
    exact q.data_nonneg p z
  exact (q.lift_spec dom p).2.2 x hx h |>.symm.le

theorem disjoint_wall (p : Densities c) {q r : Level I}
    (hd : Disjoint (tsupport q.q) (tsupport r.q)) :
    ∀ x ∈ frontier Ω, streams dom p q x * streams dom p r x = 0 := by
  intro x hx
  by_cases h : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨z,hz,rfl⟩ := h
    rw [level_values dom p q z hz,level_values dom p r z hz,Level.data,Level.data]
    by_cases hm : p.u z ∈ tsupport q.q
    · rw [image_eq_zero_of_notMem_tsupport (disjoint_left.mp hd hm),mul_zero,mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hm,mul_zero,zero_mul]
  exact mul_eq_zero_of_left ((q.lift_spec dom p).2.2 x hx h) _

theorem positive_wall (p : Densities c) {q : Level I} (hs : s ∈ Ioo 0 c.L)
    (hq : 0 < q.data p s) : ∃ x ∈ frontier Ω, 0 < streams dom p q x :=
  ⟨_,c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self hs)),(level_values dom p q s hs).symm ▸ hq⟩

/-- These two tests suffice both for curvature and for the no-exit argument. -/
theorem positive_pair (p : Densities c) (hs : s ∈ Ioo 0 c.L)
    (hr : deriv p.u s ≠ 0) (hi : I ∈ 𝓝 (p.u s)) :
    ∃ q r : Level I, Disjoint (tsupport q.q) (tsupport r.q) ∧
      deriv (streams dom p q ∘ c.ξ) s = 1 ∧ (streams dom p r ∘ c.ξ) =ᶠ[𝓝 s] 0 ∧
      0 < wallD c (streams dom p r) s ∧
      (∀ x ∈ Ω, 0 < streams dom p q x) ∧ (∀ x ∈ Ω, 0 < streams dom p r x) := by
  obtain ⟨q,r,hq,hd,⟨y,hy,hr⟩,hz,hqr⟩ := Level.pair p hs hr hi
  have hc (k : Level I) : (streams dom p k ∘ c.ξ) =ᶠ[𝓝 s] k.data p :=
    (isOpen_Ioo.eventually_mem hs).mono (level_values dom p k)
  have hz' : streams dom p r (c.ξ s) = 0 := ((hc r).trans hz).eq_of_nhds
  have hp := positive_wall dom p hs hq
  have hp' := positive_wall dom p hy hr
  have hg := (q.lift_spec dom p).1
  have hh := (r.lift_spec dom p).1
  obtain ⟨x,hx,hx'⟩ := hp'
  have hzq := (mul_eq_zero.mp (disjoint_wall dom p hqr x hx)).resolve_right hx'.ne'
  refine ⟨q,r,hqr,(hc q).deriv_eq.trans hd,(hc r).trans hz,?_,?_,?_⟩
  · exact probe_inward_pos dom hh (level_wall dom p r) ⟨x,hx,hx'⟩ hs hz'
  · exact probe_pos dom hg (level_wall dom p q) hp ⟨x,hx,hzq⟩
  · exact probe_pos dom hh (level_wall dom p r) ⟨x,hx,hx'⟩
      ⟨_,c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self hs)),hz'⟩

/-- The bracket measurement is taken on the physical field, with the
normalization removed by equality of the signed arclength slopes. -/
theorem responses (h : Parallel p (Y dom p) (V (I := I) dom p) a b d)
    (hs : s ∈ Ioo a b) (hr : deriv p.u s ≠ 0) (hi : I ∈ 𝓝 (p.u s)) :
    Collar.Responses (curvature (inlet c) s) (curvature (inlet c) (s+d)) s := by
  obtain ⟨q,r,hqr,hu,hv,hn,_,_⟩ := positive_pair dom p (h.inside hs) hr hi
  have hl (k : Level I) (z : ℝ) (hz : z ∈ Ioo 0 c.L) :
      coordinateLaplacian (streams dom p k) (c.ξ z) = 0 :=
    harmonic_wall (k.lift_spec dom p).1 (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self hz)))
  exact collar_responses (h.inside hs) (h.shifted _ hs)
    (q.lift dom p).smooth (r.lift dom p).smooth
    (hl q _ (h.inside hs)) (hl r _ (h.inside hs))
    (hl q _ (h.shifted _ hs)) (hl r _ (h.shifted _ hs))
    (parallel_cauchy h hs (level_values dom p) q)
    (parallel_cauchy h hs (level_values dom p) r) hu hv hn.ne' (parallel_bracket h hs hqr)

end SingleControl.Separate
