module
public import SingleControl.FoldArcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One overlap for the whole family of signed arcs -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}


namespace Placement
variable (Q : Placement F)

def common : Set Plane := {x | ∀ j, (Q.S j).act x ∈ Ω}

theorem opened : IsOpen Q.common := by
  rw [show Q.common = ⋂ j, (Q.S j).act ⁻¹' Ω by ext; simp [common]]
  exact isOpen_iInter_of_finite fun j => dom.isOpen.preimage (Q.S j).cont

theorem base_act (x : Plane) : (Q.S F.base).act x = x := by rw [Q.base,Move.identity_act]

theorem sub : Q.common ⊆ Ω := by
  intro x hx
  simpa only [Q.base_act] using hx F.base

theorem normal_line {s : ℝ} (hs : s ∈ Ioo F.a F.b) (j : ι) (t : ℝ) :
    (Q.S j).act (wallChart c (s,t)) = wallChart c (F.e j*s+F.d j,t) := by
  change (Q.S j).L (c.ξ s - t • (inlet c).normal s) + (Q.S j).shift =
    c.ξ (F.e j*s+F.d j) - t • (inlet c).normal (F.e j*s+F.d j)
  rw [map_sub,map_smul,sub_add_eq_add_sub]
  change (Q.S j).act (c.ξ s) - t • (Q.S j).L ((inlet c).normal s) = _
  rw [Q.point j s hs,Q.normal j s hs]

theorem agree {s : ℝ} (hs : s ∈ Ioo F.a F.b) :
    ∀ᶠ z in 𝓝 ((s,0) : Plane), z.1 ∈ Ioo F.a F.b ∧
      (wallChart c z ∈ Ω ↔ 0 < z.2) ∧ (wallChart c z ∈ Q.common ↔ 0 < z.2) := by
  have hi : ∀ᶠ z in 𝓝 ((s,0) : Plane), ∀ j,
      wallChart c (F.e j*z.1+F.d j,z.2) ∈ Ω ↔ 0 < z.2 := by
    apply eventually_all.mpr
    intro j
    have ht : Tendsto (fun z : Plane => (F.e j*z.1+F.d j,z.2)) (𝓝 (s,0))
        (𝓝 (F.e j*s+F.d j,0)) :=
      (((continuous_const.mul continuous_fst).add continuous_const).prodMk continuous_snd).continuousAt
    exact ht.eventually (wallChart_side dom (F.inside j s hs))
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hs),
    wallChart_side dom (base_inside F hs), hi] with z hz hw h
  refine ⟨hz,hw,fun hm => hw.mp (Q.sub hm),fun hp j => ?_⟩
  rw [Q.normal_line hz]
  exact (h j).mpr hp

theorem crossing {s : ℝ} (hs : s ∈ Ioo F.a F.b) :
    ∃ D : Set Plane, c.ξ s ∈ D ∧ IsOpen D ∧ IsPreconnected D ∧
      (Ω ∩ D).Nonempty ∧ IsPreconnected (Ω ∩ D) ∧
      (∃ E, IsOpen E ∧ E.Nonempty ∧ E ⊆ D \ Ω) ∧
      frontier Ω ∩ D ⊆ c.ξ '' Ioo F.a F.b ∧ (∀ x ∈ D, x ∈ Ω ↔ x ∈ Q.common) := by
  obtain ⟨J,hJ,_,ho⟩ := wallChart_local (base_inside F hs)
  obtain ⟨S,hS,T,hT,hsub⟩ := mem_nhds_prod_iff.mp
    (inter_mem hJ (Q.agree hs))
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

end Placement
end SingleControl.Fold

