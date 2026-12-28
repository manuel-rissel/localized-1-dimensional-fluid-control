module
public import SingleControl.FoldMaximumPhase
import Mathlib.Tactic.Linarith

/-! # Signed interior evaluations and density of the covered region -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

theorem centered (F : Family dom p ι) {s : ℝ} (hs : s ∈ Ioo F.a F.b) :
    ∃ q : Test F, q.η s = 1 ∧ (∀ y ∈ frontier Ω, |q.U.ψ y| ≤ 1) ∧
      ∃ a ∈ frontier Ω, ∃ b ∈ frontier Ω, q.U.ψ a ≠ q.U.ψ b := by
  obtain ⟨t,ht,ht'⟩ := exists_between hs.1
  have ht'' : t ∈ Ioo F.a F.b := ⟨ht,ht'.trans hs.2⟩
  obtain ⟨B,hB⟩ := Level.bump (inter_mem (isOpen_Ioo.mem_nhds hs)
    (isClosed_singleton.isOpen_compl.mem_nhds (show s ∉ ({t} : Set ℝ) from ht'.ne')))
  obtain ⟨q,hq⟩ := test_exists F B.contDiff B.hasCompactSupport (hB.trans inter_subset_left)
  have hs1 : q.η s = 1 := hq.symm ▸ B.eventuallyEq_one.eq_of_nhds
  refine ⟨q,hs1,?_,?_⟩
  · intro y hy
    by_cases h : ∀ j v, v ∈ Ioo F.a F.b → c.ξ (F.e j*v+F.d j) ≠ y
    · rw [q.off _ hy h,abs_zero]; exact zero_le_one
    push Not at h
    obtain ⟨j,v,hv,rfl⟩ := h
    rw [q.value j v hv,hq,abs_mul,abs_of_nonneg B.nonneg]
    have he : |F.e j| = 1 := by rcases F.orient j with h|h <;> simp [h]
    rw [he,one_mul]
    exact B.le_one
  · have hw (v : ℝ) (hv : v ∈ Ioo F.a F.b) : c.ξ v ∈ frontier Ω :=
      c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self (base_inside F hv)))
    have ht0 : q.η t = 0 := by
      rw [hq]
      exact image_eq_zero_of_notMem_tsupport fun h => (hB h).2 rfl
    refine ⟨_,hw s hs,_,hw t ht'',?_⟩
    rw [q.base hs,q.base ht'',hs1,ht0]
    exact one_ne_zero

theorem no_evaluation (F : Family dom p ι) {z x : Plane} {e : ℝ} (hz : z ∈ Ω)
    (hx : x ∈ frontier Ω) (he : e = 1 ∨ e = -1)
    (h : ∀ q : Test F, q.U.ψ z = e * q.U.ψ x) : ∀ q : Test F, q.U.ψ z = 0 := by
  by_cases ho : ∀ j s, s ∈ Ioo F.a F.b → c.ξ (F.e j*s+F.d j) ≠ x
  · intro q
    rw [h,q.off _ hx ho,mul_zero]
  push Not at ho
  obtain ⟨j,s,hs,rfl⟩ := ho
  obtain ⟨q,hη,hbnd,a,ha,b,hb,hne⟩ := centered F hs
  have hl := strict_bound dom q.harmonic ha hb hne dom.isOpen (Subset.refl _) hbnd hz
  rw [h q,q.value j s hs,hη,mul_one] at hl
  rcases he with rfl|rfl <;> rcases F.orient j with hj|hj <;> simp [hj] at hl

/-- Each copied arc lies in the relative interior of the covered region
in the closed domain. This excludes the arcs from the frontier of the
remaining open set, including points on its physical boundary. -/
theorem dense_cover (F : Family dom p ι) {K : Set Plane} (hk : IsClosed K)
    (ha : ∀ j s, s ∈ Ioo F.a F.b → c.ξ (F.e j*s+F.d j) ∉ closure (Ω \ K))
    (hb : ∀ x ∈ frontier K, x ∈ Ω → ∀ q : Test F, q.U.ψ x = 0) : Ω ⊆ K := by
  intro z hz
  by_contra hn
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr F.lt
  obtain ⟨q,_,_,a,ha',b,hb',hne⟩ := centered F hs
  have hw : ∀ x ∈ frontier (Ω \ K), |q.U.ψ x| ≤ 0 := by
    intro x hx
    suffices q.U.ψ x = 0 by simp [this]
    by_cases hi : x ∈ Ω
    · apply hb x _ hi q
      refine ⟨subset_closure (by
        by_contra h
        exact hx.2 (by rw [(dom.isOpen.sdiff hk).interior_eq]; exact ⟨hi,h⟩)),?_⟩
      intro hm
      have ho : x ∈ closure Kᶜ := closure_mono (sdiff_subset_compl Ω K) hx.1
      rw [closure_compl] at ho
      exact ho hm
    · have hΩ : x ∈ frontier Ω :=
        ⟨closure_mono sdiff_subset hx.1,fun h => hi (interior_subset h)⟩
      exact q.off x hΩ (fun j s hs h => ha j s hs (h.symm ▸ hx.1))
  exact (abs_nonneg _).not_gt (strict_bound dom q.harmonic ha' hb' hne
    (dom.isOpen.sdiff hk) sdiff_subset hw (show z ∈ Ω \ K from ⟨hz,hn⟩))

end SingleControl.Fold
