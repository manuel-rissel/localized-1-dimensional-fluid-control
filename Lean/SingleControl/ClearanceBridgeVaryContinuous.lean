module
public import SingleControl.ClearanceBridgeVaryEstimate

/-! # Continuous dependence and a common clearance radius -/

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

theorem precision (L : ℝ) (he : 0 < ε) :
    ∃ δ > 0, gronwallBound δ L δ 1 < ε := by
  have hc : Continuous (fun δ => gronwallBound δ L δ 1) := by
    by_cases hl : L = 0
    · simp only [hl,gronwallBound_K0]
      fun_prop
    simp only [gronwallBound_of_K_ne_0 hl]
    fun_prop
  have ht := (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [gronwallBound_ε0_δ0] at ht
  exact (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds he))).exists

def paths (hY : ProfileLift p Y) (F : A → Leg dom p Y I) (q : ℝ × A × Plane) :=
  phase (F q.2.1) hY q.1 q.2.2

theorem Family.paths (hY : ProfileLift p Y) (hF : Family F)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω) (hp : Avoid hY D F) :
    ContinuousOn (Vary.paths hY F) (Icc (0:ℝ) 1 ×ˢ D) := by
  rintro ⟨t,i,x⟩ ⟨ht,hx⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨L,hL,hl⟩ := velocity_lip (F i)
  obtain ⟨δ,hδ,hb⟩ := precision L (half_pos he)
  obtain ⟨U,hU,hui,hu⟩ := hF.near i hδ
  have hc : Continuous (fun q : ℝ × A × Plane => phase (F i) hY q.1 x) :=
    (phase_continuous _ _).comp (continuous_fst.prodMk continuous_const)
  have hm : Continuous (fun q : ℝ × A × Plane => q.2.2) := continuous_snd.snd
  have hc' := Metric.tendsto_nhds.mp (hc.tendsto (t,i,x)) _ (half_pos he)
  have hm' := Metric.tendsto_nhds.mp (hm.tendsto (t,i,x)) _ hδ
  have hu' := (hU.preimage (continuous_snd.fst : Continuous (fun q : ℝ × A × Plane => q.2.1))).eventually_mem
    (show (t,i,x) ∈ _ from hui)
  filter_upwards [eventually_mem_nhdsWithin,hc'.filter_mono nhdsWithin_le_nhds,
    hm'.filter_mono nhdsWithin_le_nhds,hu'.filter_mono nhdsWithin_le_nhds] with q hq hh hd huq
  obtain ⟨s,j,y⟩ := q
  obtain ⟨hs,hy⟩ := hq
  have hv : ∀ u ∈ closure Ω, ∀ v ∈ closure Ω,
      ‖velocity (F j) u - velocity (F i) v‖ ≤ L*‖u-v‖ + δ :=
    fun u hu₀ v hv₀ => (norm_sub_le_norm_sub_add_norm_sub _ (velocity (F i) u) _).trans
      ((add_le_add (hu j huq u hu₀).le (hl u hu₀ v hv₀)).trans_eq (add_comm _ _))
  have hw := estimate (δ := δ) hY (le_refl 0) hs.1 (hi _ _ hx) (hi _ _ hy)
    (fun r hr => hp _ _ hx r ⟨hr.1,hr.2.le.trans ((zero_add s).le.trans hs.2)⟩)
    (fun r hr => hp _ _ hy r ⟨hr.1,hr.2.le.trans hs.2⟩) hv
    (by rw [start]; exact hd.le)
  rw [zero_add] at hw
  exact (dist_triangle _ (phase (F i) hY s x) _).trans_lt
    ((add_lt_add ((hw.trans (gronwallBound_mono hδ.le hδ.le hL hs.2)).trans_lt hb)
      hh).trans_eq (add_halves ε))

theorem Family.clearance (hY : ProfileLift p Y) (hF : Family F) (hc : IsCompact D)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω) (hp : Avoid hY D F) :
    ∃ δ > 0, ∀ i x, (i,x) ∈ D → ∀ t ∈ Icc (0:ℝ) 1, ∀ y,
      dist y (phase (F i) hY t x) < δ → y ∉ inlet c := by
  have hv := (isCompact_Icc.prod hc).image_of_continuousOn (hF.paths hY hi hp)
  have hh : Vary.paths hY F '' (Icc (0:ℝ) 1 ×ˢ D) ⊆ (inlet c)ᶜ := by
    rintro _ ⟨⟨t,i,x⟩,⟨ht,hx⟩,rfl⟩
    exact hp i x hx t ht
  obtain ⟨δ,hδ,hb⟩ := hv.exists_thickening_subset_open (Signed.inlet_closed c).isOpen_compl hh
  exact ⟨δ,hδ,fun i x hx t ht y hy => hb (mem_thickening_iff.mpr
    ⟨_,mem_image_of_mem (Vary.paths hY F) (show (t,i,x) ∈ _ from ⟨ht,hx⟩),hy⟩)⟩

end SingleControl.ClearanceBridge.Vary
