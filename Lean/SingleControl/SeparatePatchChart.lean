module
public import SingleControl.SeparatePatchTransport
public import Boundary.Wall

/-! # A common crossing neighbourhood in the two signed arclength charts -/

@[expose] public noncomputable section
namespace SingleControl.Separate
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {a b d s : ℝ} {R : Rigid}

def wallChart (c : Arcs Ω Γ) (z : Plane) : Plane :=
  inwardChart (inlet c) z.1 z.2

/-- The oriented area factor of the actual collar agrees with the metric
factor in the Poisson bracket. At the wall this determinant is one. -/
theorem wallChart_jacobian (hs : s ∈ Ioo 0 c.L) (t : ℝ) :
    LinearMap.det (fderiv ℝ (wallChart c) (s,t)).toLinearMap =
      1 - curvature (inlet c) s * t := by
  have hf := ((inwardChart_smooth c).differentiable (by simp) (s,t)).hasFDerivAt
  have h₁ := hf.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
  have h₂ := hf.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
  have hx : fderiv ℝ (wallChart c) (s,t) (1,0) =
      (1 - curvature (inlet c) s * t) • arcT (inlet c) s :=
    h₁.unique (inwardChart_s (frenet_inlet c) hs t)
  have hy : fderiv ℝ (wallChart c) (s,t) (0,1) = -(inlet c).normal s :=
    h₂.unique (inwardChart_d (inlet c) s t)
  rw [Transit.det_columns,hx,hy]
  simp only [Transit.area,arcT,Rigidity.Arc.normal,Prod.fst_neg,Prod.snd_neg,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (1 - curvature (inlet c) s * t) * unit_inlet c hs

theorem wallChart_transverse {ρ : Plane → ℝ}
    (hn : gradient ρ (c.ξ s) ≠ 0)
    (he : c.n s = ‖gradient ρ (c.ξ s)‖⁻¹ • gradient ρ (c.ξ s)) :
    fderiv ℝ ρ (c.ξ s) (-(inlet c).normal s) < 0 := by
  have hv : (inlet c).normal s =
      c.n s 0 • ((1,0) : Plane) + c.n s 1 • ((0,1) : Plane) := by
    ext <;> simp [Rigidity.Arc.normal,inlet]
  rw [map_neg,neg_lt_zero,hv,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      ← gradient_zero,← gradient_one,he]
  simp only [PiLp.smul_apply,smul_eq_mul,mul_assoc,← mul_add]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) (LocalizedBoundary.Arc.detFactor_pos hn)

/-- Positive depth describes exactly the fluid side, uniformly for
both the depth and arclength variables near a given inlet point. -/
theorem wallChart_side (dom : Domain Ω Γ) (hs : s ∈ Ioo 0 c.L) :
    ∀ᶠ z in 𝓝 ((s,0) : Plane), wallChart c z ∈ Ω ↔ 0 < z.2 := by
  obtain ⟨ρ,hρ,_,hn,hsign,he⟩ := c.normal s (Or.inl (Ioo_subset_Icc_self hs))
  have hz : ∀ᶠ t in 𝓝 s, ρ (c.ξ t) = 0 := by
    obtain ⟨U,_,hU⟩ := dom.arc
    filter_upwards [isOpen_Ioo.eventually_mem hs,
      c.smooth.continuous.continuousAt.eventually hsign.eventually_nhds] with t ht hw
    have hw' := c.wall (Or.inl (Ioo_subset_Icc_self ht))
    exact Spatial.Chart.defining_zero hρ.continuous (hU.subset hw').2 hw
  let G (z : Plane) := fderiv ℝ ρ (wallChart c z) (-(inlet c).normal z.1)
  have hF : Continuous (wallChart c) := (inwardChart_smooth c).continuous
  have hG : Continuous G :=
    ((hρ.continuous_fderiv (by simp)).comp hF).clm_apply
      (((inlet_normal_smooth c).continuous.comp continuous_fst).neg)
  have h₀ : wallChart c (s,0) = c.ξ s := inwardChart_zero (inlet c) s
  have hneg : G (s,0) < 0 := by
    unfold G
    rw [h₀]
    exact wallChart_transverse hn he
  obtain ⟨I,hI,J,hJ,hsub⟩ := mem_nhds_prod_iff.mp
    (hG.continuousAt.eventually (gt_mem_nhds hneg))
  obtain ⟨l,r,hm,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hJ
  rw [← h₀] at hsign
  filter_upwards [prod_mem_nhds hI (isOpen_Ioo.mem_nhds hm),
    continuous_fst.continuousAt.eventually hz,
    hF.continuousAt.eventually hsign] with z hmem hz' hi
  have hanti : StrictAntiOn (fun t => ρ (inwardChart (inlet c) z.1 t)) (Ioo l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (hρ.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).continuousOn
    intro t ht
    have hd := (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (inwardChart_d (inlet c) z.1 t)
    change deriv (ρ ∘ inwardChart (inlet c) z.1) t < 0
    rw [hd.deriv]
    exact hsub (show (z.1,t) ∈ I ×ˢ J from ⟨hmem.1,hr (interior_subset ht)⟩)
  have hh := hanti.lt_iff_gt hmem.2 hm
  have hv : ρ (inwardChart (inlet c) z.1 0) = 0 := by
    rw [inwardChart_zero]
    exact hz'
  rw [hv] at hh
  exact hi.trans hh

/-- The prescribed matching of the wall and its unit normal determines
the action on the full signed normal rays. -/
theorem wallChart_rigid (hξ : R.act (c.ξ s) = c.ξ (s+d))
    (hn : R.linear ((inlet c).normal s) = (inlet c).normal (s+d)) (t : ℝ) :
    R.act (wallChart c (s,t)) = wallChart c (s+d,t) := by
  change rotation R (c.ξ s - t • (inlet c).normal s) + R.p =
    c.ξ (s+d) - t • (inlet c).normal (s+d)
  rw [map_sub,map_smul,sub_add_eq_add_sub]
  change R.act (c.ξ s) - t • R.linear ((inlet c).normal s) = _
  rw [hξ,hn]

/-- The inverse function theorem gives a source neighbourhood on which
open subrectangles have open images. -/
theorem wallChart_local (hs : s ∈ Ioo 0 c.L) :
    ∃ J ∈ 𝓝 ((s,0) : Plane), InjOn (wallChart c) J ∧
      ∀ U ⊆ J, IsOpen U → IsOpen (wallChart c '' U) := by
  have hdet : LinearMap.det (fderiv ℝ (wallChart c) (s,0)).toLinearMap ≠ 0 := by
    rw [wallChart_jacobian hs]
    simp
  let A := (fderiv ℝ (wallChart c) (s,0)).toContinuousLinearEquivOfDetNeZero hdet
  have hF : ContDiff ℝ ∞ (wallChart c) := inwardChart_smooth c
  have hd : HasFDerivAt (wallChart c) (A : Plane →L[ℝ] Plane) (s,0) := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ (wallChart c) (s,0) from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (hF.differentiable (by simp) _).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hF.contDiffAt.toOpenPartialHomeomorph (wallChart c) hd hn
  exact ⟨e.source,e.open_source.mem_nhds
    (hF.contDiffAt.mem_toOpenPartialHomeomorph_source hd hn),e.injOn,
    fun U hu ho => e.isOpen_image_of_subset_source ho hu⟩

theorem wallChart_overlap (dom : Domain Ω Γ) (hs : s ∈ Ioo a b)
    (hi : Ioo a b ⊆ Ioo 0 c.L)
    (hshift : ∀ t ∈ Ioo a b, t+d ∈ Ioo 0 c.L)
    (hR : ∀ t ∈ Ioo a b, R.act (c.ξ t) = c.ξ (t+d) ∧
      R.linear ((inlet c).normal t) = (inlet c).normal (t+d)) :
    ∀ᶠ z in 𝓝 ((s,0) : Plane), z.1 ∈ Ioo a b ∧
      (wallChart c z ∈ Ω ↔ 0 < z.2) ∧ (R.act (wallChart c z) ∈ Ω ↔ 0 < z.2) := by
  have hmap : Tendsto (fun z : Plane => (z.1+d,z.2)) (𝓝 (s,0)) (𝓝 (s+d,0)) :=
    ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousAt
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hs),
    wallChart_side dom (hi hs), hmap.eventually (wallChart_side dom (hshift _ hs))]
    with z hz hw hw'
  refine ⟨hz,hw,?_⟩
  rw [show R.act (wallChart c z) = wallChart c (z.1+d,z.2) from
    wallChart_rigid (hR _ hz).1 (hR _ hz).2 z.2]
  exact hw'

/-- A crossing set at any specified arclength. Its fluid side is connected
and lies in both domains. Its exterior side contains a nonempty open set.
The wall in the set belongs entirely to the prescribed matching interval. -/
theorem crossing_domain (dom : Domain Ω Γ) (hs : s ∈ Ioo a b)
    (hi : Ioo a b ⊆ Ioo 0 c.L)
    (hshift : ∀ t ∈ Ioo a b, t+d ∈ Ioo 0 c.L)
    (hR : ∀ t ∈ Ioo a b, R.act (c.ξ t) = c.ξ (t+d) ∧
      R.linear ((inlet c).normal t) = (inlet c).normal (t+d)) :
    ∃ D : Set Plane, c.ξ s ∈ D ∧ IsOpen D ∧ IsPreconnected D ∧
      (Ω ∩ D).Nonempty ∧ IsPreconnected (Ω ∩ D) ∧
      (∃ E, IsOpen E ∧ E.Nonempty ∧ E ⊆ D \ Ω) ∧
      frontier Ω ∩ D ⊆ c.ξ '' Ioo a b ∧ (∀ x ∈ D, x ∈ Ω ↔ R.act x ∈ Ω) := by
  obtain ⟨J,hJ,_,ho⟩ := wallChart_local (hi hs)
  obtain ⟨S,hS,T,hT,hsub⟩ := mem_nhds_prod_iff.mp
    (inter_mem hJ (wallChart_overlap dom hs hi hshift hR))
  obtain ⟨l,r,hsl,hS'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨k,m,hkm,hT'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  let Q := Ioo l r ×ˢ Ioo k m
  let M := Ioo l r ×ˢ Ioo k 0
  let P := Ioo l r ×ˢ Ioo 0 m
  have hQ : Q ⊆ S ×ˢ T := fun _ h => ⟨hS' h.1,hT' h.2⟩
  have hM : M ⊆ Q := fun _ h => ⟨h.1,h.2.1,h.2.2.trans hkm.2⟩
  have hP : P ⊆ Q := fun _ h => ⟨h.1,hkm.1.trans h.2.1,h.2.2⟩
  have hJ' : Q ⊆ J := fun _ h => (hsub (hQ h)).1
  let F := wallChart c
  let D := F '' Q
  let E := F '' M
  have hF : Continuous F := (inwardChart_smooth c).continuous
  have h₀ : c.ξ s ∈ D := ⟨(s,0),⟨hsl,hkm⟩,inwardChart_zero (inlet c) s⟩
  have he : IsOpen E := ho M (hM.trans hJ') (isOpen_Ioo.prod isOpen_Ioo)
  have hout : E ⊆ D \ Ω := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨mem_image_of_mem F (hM hz),
      fun h => hz.2.2.not_ge (((hsub (hQ (hM hz))).2.2.1.mp h).le)⟩
  have hin : Ω ∩ D = F '' P := by
    ext x
    constructor
    · rintro ⟨hx,z,hz,rfl⟩
      exact ⟨z,⟨hz.1,(hsub (hQ hz)).2.2.1.mp hx,hz.2.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(hsub (hQ (hP hz))).2.2.1.mpr hz.2.1,mem_image_of_mem F (hP hz)⟩
  refine ⟨D,h₀,ho Q hJ' (isOpen_Ioo.prod isOpen_Ioo),
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image F hF.continuousOn,
    ?_,?_,⟨E,he,?_,hout⟩,?_,?_⟩
  · obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hkm.2
    rw [hin]
    exact ⟨F (s,t),(s,t),⟨hsl,ht⟩,rfl⟩
  · rw [hin]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image F hF.continuousOn
  · obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hkm.1
    exact ⟨F (s,t),(s,t),⟨hsl,ht⟩,rfl⟩
  · rintro x ⟨hx,⟨t,v⟩,hz,rfl⟩
    have hv : v = 0 := by
      rcases lt_trichotomy v 0 with h|h|h
      · have hE : F (t,v) ∈ E := ⟨(t,v),⟨hz.1,hz.2.1,h⟩,rfl⟩
        obtain ⟨_,hw,hw'⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually
          (he.eventually_mem hE)).exists
        exact False.elim ((hout hw').2 hw)
      · exact h
      · exact False.elim (hx.2 (dom.isOpen.interior_eq.symm ▸
          (show F (t,v) ∈ Ω from (hsub (hQ hz)).2.2.1.mpr h)))
    subst v
    exact ⟨t,(hsub (hQ hz)).2.1,(inwardChart_zero (inlet c) t).symm⟩
  · rintro x ⟨z,hz,rfl⟩
    exact (hsub (hQ hz)).2.2.1.trans (hsub (hQ hz)).2.2.2.symm

end SingleControl.Separate
