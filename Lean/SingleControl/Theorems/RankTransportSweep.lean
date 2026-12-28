module

public import SingleControl.Theorems.RankTransportFrame

/-! # Keeping the periodic source and test in one patch for a short time -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter FlowAnalysis ControlFoundations
open TorusFourier PhysicalPhaseSpace
open RealSmoothSobolev hiding smoothImage
open AdjointScalar (scalars encode curl velocity velocity_div)
open DistributionScalarGroup (U U_zero U_add U_inv U_bound U_velocity scalar_generator)
open DistributionCancel (transport transport_lie)
open Counting (periodicL2 smoothImage periodicVorticities periodic_smooth)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {Y : SmoothField} {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}
  {ω : Set Torus} {q : ℝ → scalars} {t : ℝ}

open AdjointSpatial (support spin support_spin spin_leray)
open AdjointMean (bump bump_support center center_eq mean_center support_center)
open AdjointTests (source source_mem source_support)
open AdjointStable (Preserves scaled_convection scaled_realize)
open LocalizedProjectedSpanning (Source)
open PhysicalMeanZeroDensity
open NormalizedLocalizedBump (Data)
open SmoothFamily (LocalForcingAvailable)

variable {M : Submodule ℝ periodicL2}

open AdjointPush (push push_tsupport)

private theorem tube {X : Type} [TopologicalSpace X] {K O : Set X}
    (ho : IsOpen O) (hk : IsCompact K) (hi : K ⊆ O)
    (f : ℝ → X → X) (hf : Continuous (fun z : ℝ × X => f z.1 z.2))
    (h₀ : ∀ x, f 0 x = x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ r : ℝ, |r| ≤ |t| → f r '' K ⊆ O := by
  have he : ({0} : Set ℝ) ×ˢ K ⊆ (fun z : ℝ × X => f z.1 z.2) ⁻¹' O := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    change r = 0 at hr
    change f r x ∈ O
    rw [hr,h₀]
    exact hi hx
  obtain ⟨V,W,hV,_,hv,hw,hvw⟩ := generalized_tube_lemma isCompact_singleton hk
    (ho.preimage hf) he
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hv (mem_singleton _)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rintro r hr _ ⟨x,hx,rfl⟩
  have hm : r ∈ V := hδV (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht ⊢
    exact hr.trans_lt ht)
  exact hvw (show (r,x) ∈ V ×ˢ W from ⟨hm,hw hx⟩)

theorem short_visits (ho : IsOpen ω) (s : Source ω) {K : Set Torus}
    (hk : IsCompact K) (hi : K ⊆ ω) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ r : ℝ, |r| ≤ |t| →
      ProjectedFlowAccessibility.family s r '' K ⊆ ω :=
  tube ho hk hi (fun r => ProjectedFlowAccessibility.family s r)
    (ProjectedFlowAccessibility.family_continuous s)
    (fun x => by rw [ProjectedFlowAccessibility.family_zero]; rfl)

theorem shifted_local (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hl : LocalForcingAvailable m E ω) (d : Data ω)
    (s : Source ω) (F : SmoothField) (r : ℝ)
    (h : ProjectedFlowAccessibility.family s (-r) '' support F ⊆ ω) :
    smoothImage (advect (source_div s) r (curl F)) ∈ periodicSpace M d := by
  rw [advect_curl]
  apply localized_curl hM hl d
  unfold support
  rw [push_tsupport,AdjointTests.source_velocity]
  exact h

theorem short_periodic_curl (hc : IsClosed (M : Set periodicL2))
    (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (ho : IsOpen ω) (hl : LocalForcingAvailable m E ω)
    (d : Data ω) (s : Source ω) {F : SmoothField} (hF : support F ⊆ ω) :
    ∀ᶠ t : ℝ in 𝓝 0, smoothImage (U _ (source_div s) t (curl F)) ∈ periodicSpace M d := by
  let K := support F ∪ support (source s)
  have hk : IsCompact K :=
    ((AdjointSpatial.support_closed F).union (AdjointSpatial.support_closed (source s))).isCompact
  let N := periodicSpace M d
  have hN : IsClosed (N : Set periodicL2) := enlarged_closed hc _
  filter_upwards [short_visits ho s hk (union_subset hF (source_support s))] with t ht
  let v := fun r => U _ (source_div s) r (curl F)
  let w := fun r => smoothImage (advect (source_div s) (r-t) (v r))
  let I := Icc (min 0 t) (max 0 t)
  have hh (r : ℝ) (hr : r ∈ I) : |-(r-t)| ≤ |t| := by
    change r ∈ Icc (min 0 t) (max 0 t) at hr
    rcases le_total 0 t with hp|hn
    · rw [min_eq_left hp,max_eq_right hp] at hr
      rw [abs_neg,abs_of_nonneg hp,abs_le]
      constructor <;> linarith [hr.1,hr.2]
    rw [min_eq_right hn,max_eq_left hn] at hr
    rw [abs_neg,abs_of_nonpos hn,abs_le]
    constructor <;> linarith [hr.1,hr.2]
  have hz : N.mkQL (w 0) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    unfold w v
    rw [U_zero]
    apply shifted_local hM hl d s
    exact (image_mono subset_union_left).trans
      (ht _ (hh 0 ⟨min_le_left _ _,le_max_left _ _⟩))
  have hd (r : ℝ) (hr : r ∈ I) : HasDerivAt (fun a => N.mkQL (w a)) 0 r := by
    let p := transport (velocity (v r)) (curl (lerayField (source s)))
    have hp : -smoothImage (advect (source_div s) (r-t) p) ∈ N := by
      apply N.neg_mem
      unfold p
      rw [AdjointScalar.curl_leray,transport_spin]
      apply shifted_local hM hl d s
      exact (image_mono ((support_spin _ _).trans subset_union_right)).trans (ht _ (hh r hr))
    have he := (Submodule.Quotient.mk_eq_zero N).mpr hp
    exact (N.mkQL.hasFDerivAt.comp_hasDerivAt r
      (frame_derivative (source_div s) (curl F) t r)).congr_deriv he
  have hw : ContinuousOn (fun r => N.mkQL (w r)) I :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have h := constant_of_has_deriv_right_zero hw
    (fun r hr => (hd r (mem_Icc_of_Ico hr)).hasDerivWithinAt)
  have he : N.mkQL (w t) = 0 := (h t ⟨min_le_right _ _,le_max_right _ _⟩).trans
    ((h 0 ⟨min_le_left _ _,le_max_left _ _⟩).symm.trans hz)
  have hend : w t ∈ N := (Submodule.Quotient.mk_eq_zero N).mp he
  simpa only [w,v,sub_self,advect_zero] using hend

end SingleControl.Theorems.RankTransport
