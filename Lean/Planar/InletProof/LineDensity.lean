module

public import Planar.InletProof.GraphLines

/-! # Transverse density in the dual of the velocity space -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

/-- The zero set of an H¹ function spreads to the closure on almost
every line. An open subset of the line suffices for the zero data. -/
theorem line_zero {u : Plane → ℝ} (hm : AEMeasurable u) (h : LineContinuous u)
    {A V : Set Plane} (ha : IsOpen A) (hv : IsOpen V)
    (hz : ∀ᵐ p : Plane, p ∈ A → u p = 0)
    (hd : ∀ p ∈ V, p.2 ∈ closure {y | (p.1, y) ∈ A}) :
    ∀ᵐ p : Plane, p ∈ V → u p = 0 := by
  let w := hm.mk u
  have hw : Measurable w := hm.measurable_mk
  have he : ∀ᵐ p : Plane, p ∈ V → w p = 0 := by
    refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume) ?_).mpr ?_
    · simp only [imp_iff_not_or]
      exact hv.measurableSet.compl.union (measurableSet_eq_fun hw measurable_const)
    filter_upwards [h,Measure.ae_ae_of_ae_prod hz,
      Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with x hx hz' hw'
    obtain ⟨f,hf,he⟩ := hx
    have hop : IsOpen {y | (x, y) ∈ A} :=
      ha.preimage (continuous_const.prodMk continuous_id)
    have hloc : f =ᵐ[volume.restrict {y | (x,y) ∈ A}] (fun _ => (0:ℝ)) := by
      refine (ae_restrict_iff' hop.measurableSet).mpr ?_
      filter_upwards [he,hz'] with y h₁ h₂
      exact fun hy => h₁.trans (h₂ hy)
    have hh : closure {y | (x,y) ∈ A} ⊆ {y | f y = 0} :=
      closure_minimal (fun _ hy => Measure.eqOn_open_of_ae_eq hloc hop
        hf.continuousOn continuousOn_const hy) (isClosed_eq hf continuous_const)
    filter_upwards [he,hw'] with y hy he'
    exact fun hxy => (hy.trans he').symm.trans (hh (hd (x,y) hxy))
  filter_upwards [hm.ae_eq_mk,he] with p hp hp'
  exact fun h => hp.trans (hp' h)

def Transverse (Ω A : Set Plane) : Prop :=
  ∃ V H : Set Plane, IsOpen V ∧ IsOpen H ∧ Ω ⊆ V ∪ H ∧
    (∀ p ∈ V, p.2 ∈ closure {y | (p.1,y) ∈ A}) ∧
    (∀ p ∈ H, p.1 ∈ closure {x | (x,p.2) ∈ A})

/-- A test limit cannot be supported on the bad labels if good labels
are dense in one coordinate direction locally around each point. -/
theorem graph_zero (dom : Domain Ω Γ) {z : Scalar Ω} {G : H Ω} (h : DirichletGraph z G)
    {A : Set Plane} (ha : IsOpen A) (hs : A ⊆ Ω) (ht : Transverse Ω A)
    (hz : ∀ᵐ p ∂volume.restrict A, z p = 0) : z = 0 := by
  obtain ⟨V,H,hv,hh,hu,hv',hh'⟩ := ht
  let u := Ω.indicator (⇑z)
  have hm : AEMeasurable u := (aemeasurable_indicator_iff dom.isOpen.measurableSet).mpr
    (Lp.aestronglyMeasurable z).aemeasurable
  have h0 : ∀ᵐ p : Plane, p ∈ A → u p = 0 := by
    filter_upwards [(ae_restrict_iff' ha.measurableSet).mp hz] with p hp
    exact fun h => (indicator_of_mem (hs h) _).trans (hp h)
  have he : MeasurePreserving (Prod.swap : Plane → Plane) volume volume :=
    Measure.measurePreserving_swap
  have h₁ := line_zero hm (graph_vertical dom h) ha hv h0 hv'
  have h₂ := line_zero (hm.comp_quasiMeasurePreserving he.quasiMeasurePreserving)
    (graph_horizontal dom h) (ha.preimage continuous_swap) (hh.preimage continuous_swap)
    (he.quasiMeasurePreserving.ae h0) (fun p hp => hh' p.swap hp)
  apply Lp.ext
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,ae_restrict_of_ae h₁,
    ae_restrict_of_ae (he.quasiMeasurePreserving.ae h₂),Lp.coeFn_zero ℝ 2
      (volume.restrict Ω)] with p hp hy hx he'
  rw [he',Pi.zero_apply,← indicator_of_mem hp (⇑z)]
  exact (hu hp).elim hy (fun h => hx h)

end Planar.InletProof
