module
public import SingleControl.ClearanceBridgeSelectorJoint

/-! # A smooth ambient extension of the inlet parameter -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}


open scoped Manifold

/-- Local inverse coordinates glue on the compact subarc. No restriction
is needed on values on the rest of the frontier, since the density
vanishes there. -/
theorem inlet_coordinate (dom : Domain Ω Γ) (c : Arcs Ω Γ) :
    ∃ w : Plane → ℝ, ContDiff ℝ ∞ w ∧ ∀ s ∈ Ioo 0 c.L, w (c.ξ s) = s := by
  classical
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  let K := d.ξ '' Icc (1:ℝ) 4
  have hK : IsClosed K := d.compact_subarc.isClosed
  have hsub : Icc (1:ℝ) 4 ⊆ Ioo (0:ℝ) 5 :=
    Icc_subset_Ioo (by norm_num) (by norm_num)
  let f := Function.invFunOn d.ξ (Ioo (0:ℝ) 5)
  let R := fun x => {z : ℝ | x ∈ K → z = f x}
  have hcv (x : Plane) : Convex ℝ (R x) := (convex_singleton (f x)).setOfPred_const_imp
  have hloc (x : Plane) : ∃ U ∈ 𝓝 x, ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g U ∧
      ∀ z ∈ U, g z ∈ R z := by
    by_cases h : x ∈ K
    · obtain ⟨y,hy,rfl⟩ := h
      obtain ⟨a,ha⟩ := d.coordinate_near (hsub hy)
      obtain ⟨U,hU,hu⟩ := eventually_iff_exists_mem.mp ha
      refine ⟨U,hU,a,fun z hz => (hu z hz).1.contDiffWithinAt,?_⟩
      intro z hz hk
      obtain ⟨t,ht,rfl⟩ := hk
      obtain ⟨hi,hi'⟩ := (hu _ hz).2 (d.wall (d.image (hsub ht)))
      exact (d.inj hi (hsub ht) hi').trans (d.inj.leftInvOn_invFunOn (hsub ht)).symm
    exact ⟨Kᶜ,hK.isOpen_compl.mem_nhds h,fun _ => 0,contDiffOn_const,
      fun z hz h => False.elim (hz h)⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Plane)
    (n := ⊤) hcv (fun x => by
      obtain ⟨U,hU,g,hs,hm⟩ := hloc x
      exact ⟨U,hU,g,contMDiffOn_iff_contDiffOn.mpr hs,hm⟩)
  refine ⟨c.inletPos ∘ g,c.inlet_smooth.comp (contMDiff_iff_contDiff.mp g.contMDiff),?_⟩
  intro s hs
  obtain ⟨y,hy,he⟩ := Separate.inlet_label hs
  have hy' : y ∈ Icc (1:ℝ) 4 := ⟨hy.1.le,by linarith [hy.2]⟩
  have hv : d.ξ y = c.ξ s := (hd.inlet _ (Ioo_subset_Icc_self hy)).trans (congrArg c.ξ he)
  have hgy : g (d.ξ y) = y := (hg _ (mem_image_of_mem d.ξ hy')).trans
    (d.inj.leftInvOn_invFunOn (hsub hy'))
  rw [Function.comp_apply,← hv,hgy,he]

end SingleControl.ClearanceBridge.Vary
