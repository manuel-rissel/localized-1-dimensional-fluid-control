module
public import SingleControl.FoldTest
public import SingleControl.PoleData
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Ring

/-! # Cancellation of wall fluxes over signed arclength copies -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open scoped ContDiff Topology Function

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}
  {z : Plane} {G : Plane → ℝ}

private theorem on_frontier (dom : Domain Ω Γ) {s : ℝ} (hs : s ∈ Icc 0 c.L) :
    c.ξ s ∈ frontier Ω := by
  have h := c.wall (Or.inl hs)
  obtain ⟨U,_,e⟩ := dom.arc
  exact (e.subset h).2

private theorem wall_continuous (dom : Domain Ω Γ) (c : Arcs Ω Γ)
    (P : Pole.Green Ω z G) (hz : z ∈ Ω) :
    ContinuousOn (wallD c G) (Icc 0 c.L) := by
  have h : MapsTo c.ξ (Icc 0 c.L) {z}ᶜ := by
    intro s hs he
    have hm := (on_frontier dom hs).2
    change c.ξ s = z at he
    rw [he,dom.isOpen.interior_eq] at hm
    exact hm hz
  have hd := (P.smooth.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).comp
    c.smooth.continuous.continuousOn h
  have hn : Continuous (inlet c).normal := by
    have h₀ (i : Fin 2) : Continuous fun t => c.n t i :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).continuous.comp c.regular.continuous
    exact (h₀ 0).prodMk (h₀ 1)
  exact hd.clm_apply hn.neg.continuousOn

private theorem folded_continuous (F : Family dom p ι) (P : Pole.Green Ω z G)
    (hz : z ∈ Ω) (j : ι) :
    ContinuousOn (fun s => F.e j * wallD c G (F.e j*s + F.d j)) (Icc F.a F.b) := by
  have hc : Continuous fun s => F.e j*s + F.d j := by fun_prop
  have hm : MapsTo (fun s => F.e j*s + F.d j) (Ioo F.a F.b) (Ioo 0 c.L) :=
    fun s hs => F.inside j s hs
  have hm' := hm.closure hc
  rw [closure_Ioo F.lt.ne,closure_Ioo c.pos.ne] at hm'
  exact continuousOn_const.mul ((wall_continuous dom c P hz).comp hc.continuousOn hm')

/-- Both orientations preserve arclength measure. -/
private theorem affine_isometry (e d : ℝ) (he : e = 1 ∨ e = -1) :
    ∃ R : ℝ ≃ᵐ ℝ, MeasurePreserving R volume volume ∧ ∀ s, R s = e*s+d := by
  rcases he with rfl|rfl
  · exact ⟨MeasurableEquiv.addRight d,measurePreserving_add_right volume d,
      fun s => by rw [one_mul]; rfl⟩
  exact ⟨(MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addRight d),
    (measurePreserving_add_right volume d).comp (Measure.measurePreserving_neg volume),
    fun s => by rw [neg_one_mul]; rfl⟩

private theorem cancel_folded (P : Pole.Green Ω z G) (hz : z ∈ Ω)
    (q : Test F) (hq : q.U.ψ z = 0) :
    (∫ s in Ioo F.a F.b, q.η s * ∑ j, F.e j * wallD c G (F.e j*s + F.d j)) = 0 := by
  choose R hm hR using fun j => affine_isometry (F.e j) (F.d j) (F.orient j)
  let D (j : ι) := R j '' Ioo F.a F.b
  let g (t : ℝ) := q.U.ψ (c.ξ t) * wallD c G t
  have sub (j) : D j ⊆ Ioo 0 c.L := by
    rintro _ ⟨s,hs,rfl⟩
    rw [hR]
    exact F.inside j s hs
  have hdis : Pairwise (Disjoint on D) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    rw [hR,hR] at he
    exact F.apart i j hij s hs t ht he.symm
  have hmeas (j) : MeasurableSet (D j) :=
    (R j).measurableEmbedding.measurableSet_image' measurableSet_Ioo
  have hg : IntegrableOn g (Icc 0 c.L) :=
    (((q.U.smooth.continuous.comp c.smooth.continuous).continuousOn).mul
      (wall_continuous dom c P hz)).integrableOn_compact isCompact_Icc
  have hc : (∫ t in Ioo 0 c.L, g t) = 0 := by
    refine P.cancel c dom q.U q.harmonic ?_ hq
    intro x hx hn
    exact q.off x hx (fun j s hs he => hn ⟨_,F.inside j s hs,he⟩)
  have he : (∫ t in Ioo 0 c.L, g t) = ∫ t in ⋃ j, D j, g t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (iUnion_subset sub) ?_
    rintro t ⟨ht,hn⟩
    refine mul_eq_zero_of_left (q.off _ (on_frontier dom (Ioo_subset_Icc_self ht)) ?_) _
    intro j s hs hh
    have hj := c.inj (Or.inl (Ioo_subset_Icc_self (F.inside j s hs)))
      (Or.inl (Ioo_subset_Icc_self ht)) hh
    exact hn (mem_iUnion.mpr ⟨j,s,hs,(hR j s).trans hj⟩)
  rw [he,integral_iUnion_fintype hmeas hdis (fun j =>
    hg.mono_set ((sub j).trans Ioo_subset_Icc_self))] at hc
  have hint (j : ι) : IntegrableOn (fun s => q.η s *
      (F.e j * wallD c G (F.e j*s + F.d j))) (Ioo F.a F.b) :=
    ((q.smooth.continuous.continuousOn.mul (folded_continuous F P hz j)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  refine Eq.trans (Finset.sum_congr rfl ?_) hc
  intro j _
  have hj := setIntegral_map_equiv (μ := volume) (R j) g (D j)
  unfold D at hj
  rw [(hm j).map_eq,preimage_image_eq _ (R j).injective] at hj
  refine Eq.trans ?_ hj.symm
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only [g]
  rw [hR,q.value j s hs]
  ring

/-- Green cancellation against all test traces forces the signed sum of
normal derivatives to vanish pointwise throughout the open base arc. -/
theorem flux (P : Pole.Green Ω z G) (hz : z ∈ Ω)
    (hzero : ∀ q : Test F, q.U.ψ z = 0) :
    ∀ s ∈ Ioo F.a F.b, ∑ j, F.e j * wallD c G (F.e j*s + F.d j) = 0 := by
  let w (s : ℝ) := ∑ j, F.e j * wallD c G (F.e j*s + F.d j)
  have hw : ContinuousOn w (Ioo F.a F.b) :=
    (continuousOn_finsetSum _ (fun j _ => folded_continuous F P hz j)).mono
      Ioo_subset_Icc_self
  have hh : ∀ᵐ s ∂volume, s ∈ Ioo F.a F.b → w s = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hw.locallyIntegrableOn measurableSet_Ioo) ?_
    intro η hs hc hi
    obtain ⟨q,rfl⟩ := test_exists F hs hc hi
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo F.a F.b)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hi h)),zero_smul])]
    exact cancel_folded P hz q (hzero q)
  have ha : w =ᵐ[volume.restrict (Ioo F.a F.b)] 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hh
  exact fun _ hs => Measure.eqOn_open_of_ae_eq ha isOpen_Ioo hw continuousOn_const hs

end SingleControl.Fold
