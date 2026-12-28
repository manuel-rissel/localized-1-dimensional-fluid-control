module

public import SingleControl.Theorems.RankTransportPatch
public import Planar.InteriorProof.CompactReturn

/-! # Compact supports during short linearised evolutions

The moving-frame derivative supplied by the autonomous Euler construction
is restricted to the exterior of the swept compact set. No regularity of
the lifted L² solution is used.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage
open Counting (vorticities)
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {e : VorticityEvolution Ω D}
  {N : Submodule ℝ (Scalar Ω)}

open Planar.Interior.Transport (Pull Solution solution)

variable {K : Set Plane} {ψ : Plane → ℝ}

theorem short_sweep (p : Pull Ω ψ) (hK : IsCompact K) (hD : IsOpen D) (hsub : K ⊆ D) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ B : Set Plane, IsCompact B ∧ B ⊆ D ∧
      ∀ r : ℝ, |r| ≤ |t| → p.g.Φ r '' K ⊆ B := by
  let Φ := fun z : ℝ × Plane => p.g.Φ z.1 z.2
  have hh : ({0} : Set ℝ) ×ˢ K ⊆ Φ ⁻¹' D := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    change r = 0 at hr
    change p.g.Φ r x ∈ D
    rw [hr,p.g.identity]
    exact hsub hx
  obtain ⟨V,W,hV,_,hv,hw,hvw⟩ := generalized_tube_lemma isCompact_singleton hK
    (hD.preimage p.g.joint.continuous) hh
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hv (mem_singleton _)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  let I := Icc (-|t|) |t|
  refine ⟨Φ '' (I ×ˢ K),(isCompact_Icc.prod hK).image p.g.joint.continuous,?_,?_⟩
  · rintro _ ⟨⟨r,x⟩,⟨hr,hx⟩,rfl⟩
    have hm : r ∈ V := hδV (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht ⊢
      exact (abs_le.mpr hr).trans_lt ht)
    exact hvw (show (r,x) ∈ V ×ˢ W from ⟨hm,hw hx⟩)
  intro r hr y hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨(r,x),⟨abs_le.mp hr,hx⟩,rfl⟩

theorem exterior_zero {B : Set Plane} (hb : MeasurableSet B) (f : Scalar Ω) :
    LpToLpRestrictCLM Plane ℝ ℝ (volume.restrict Ω) 2 Bᶜ f = 0 ↔
      ∀ᵐ x ∂volume.restrict Ω, x ∉ B → f x = 0 := by
  change _ ↔ ∀ᵐ x ∂volume.restrict Ω, x ∈ Bᶜ → f x = 0
  rw [← ae_restrict_iff' hb.compl]
  have he := LpToLpRestrictCLM_coeFn ℝ Bᶜ f
  have hz := Lp.coeFn_zero ℝ 2 ((volume.restrict Ω).restrict Bᶜ)
  constructor
  · intro h
    rw [h] at he
    exact he.symm.trans hz
  intro h
  apply Lp.ext
  exact he.trans (EventuallyEq.trans h hz.symm)

theorem small_time_support {u : tests dom D} (a : Solution u)
    (ho : IsOpen D) {f : Scalar Ω} (hf : f ∈ patchTests Ω D) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ B : Set Plane, IsCompact B ∧ B ⊆ D ∧
      ∀ᵐ x ∂volume.restrict Ω, x ∉ B → a.m.ev.U t f x = 0 := by
  obtain ⟨v,hv,hvD⟩ := hf
  let p := a.pull
  let K := tsupport v ∪ tsupport (Tests.ζ u)
  have hK : IsCompact K := hv.2.1.isCompact.union (Tests.represents u).2.1.isCompact
  have hKD : K ⊆ D := union_subset hvD (Tests.support u)
  have hfK : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → f x = 0 := by
    filter_upwards [hv.2.2.2] with x hx h
    exact hx.symm.trans (image_eq_zero_of_notMem_tsupport fun hm => h (Or.inl hm))
  have hg (g : Scalar Ω) : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → a.m.ev.correction g x = 0 := by
    filter_upwards [a.correction g,ae_restrict_mem dom.isOpen.measurableSet] with x hx hi h
    have he : planarLap (Tests.stream u) =ᶠ[𝓝 x] Tests.ζ u := by
      filter_upwards [dom.isOpen.mem_nhds hi] with y hy using Tests.laplacian u y hy
    have hζ : x ∉ tsupport (Tests.ζ u) := fun hm => h (Or.inr hm)
    rw [hx,he.fderiv_eq,fderiv_of_notMem_tsupport ℝ hζ]
    rfl
  filter_upwards [short_sweep p hK ho hKD] with t ht
  obtain ⟨B,hB,hBD,hmove⟩ := ht
  let L := LpToLpRestrictCLM Plane ℝ ℝ (volume.restrict Ω) 2 Bᶜ
  let W := fun r => p.P t (p.P (-r) (a.m.ev.U r f))
  let I := Icc (min 0 t) (max 0 t)
  have support (r : ℝ) (hr : r ∈ I) (g : Scalar Ω)
      (h : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → g x = 0) : L (p.P t (p.P (-r) g)) = 0 := by
    rw [← p.add]
    apply (exterior_zero hB.measurableSet _).mpr
    have hb : |-(t + -r)| ≤ |t| := by
      rcases le_total 0 t with hp|hn
      · change r ∈ Icc (min 0 t) (max 0 t) at hr
        rw [min_eq_left hp,max_eq_right hp] at hr
        rw [abs_neg,abs_of_nonneg hp,abs_le]
        constructor <;> linarith [hr.1,hr.2]
      change r ∈ Icc (min 0 t) (max 0 t) at hr
      rw [min_eq_right hn,max_eq_left hn] at hr
      rw [abs_neg,abs_of_nonpos hn,abs_le]
      constructor <;> linarith [hr.1,hr.2]
    filter_upwards [p.support (t + -r) h] with x hx hn using hx fun h => hn (hmove _ hb h)
  have h₀ : L (W 0) = 0 := by
    unfold W
    rw [a.m.ev.zero]
    exact support 0 ⟨min_le_left _ _,le_max_left _ _⟩ f hfK
  have hd (r : ℝ) (hr : r ∈ I) : HasDerivAt (fun s => L (W s)) 0 r := by
    have he := support r hr _ (hg (a.m.ev.U r f))
    rw [← he]
    exact L.hasFDerivAt.comp_hasDerivAt r ((p.P t).hasFDerivAt.comp_hasDerivAt r (a.moving f r))
  have hc : ContinuousOn (fun r => L (W r)) I :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have h := constant_of_has_deriv_right_zero hc
    (fun r hr => (hd r (mem_Icc_of_Ico hr)).hasDerivWithinAt)
  have ht : L (W t) = 0 := (h t ⟨min_le_right _ _,le_max_right _ _⟩).trans
    ((h 0 ⟨min_le_left _ _,le_max_left _ _⟩).symm.trans h₀)
  refine ⟨B,hB,hBD,(exterior_zero hB.measurableSet _).mp ?_⟩
  simpa only [W,← p.add,add_neg_cancel,p.zero] using ht

end SingleControl.Theorems.RankTransport
