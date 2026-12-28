module

public import Planar.Multiple.Diagonal

/-! # Joint continuity with variable start and end times -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Passage
open Seed (Advance)
variable {s t r : ℝ} {v u z : X Ω} {a : EnergyVelocity Ω ν T (val Ω v) F}

/-- The graph condition on the closed time triangle. -/
def Evolves (ν T : ℝ) (F : ℝ → H Ω) (S : ℝ → ℝ → X Ω → X Ω) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ u, Link ν F s t u (S t s u)

theorem exists_flow (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ) :
    ∃ S, Evolves ν T F S := by
  have he (t s : ℝ) (u : X Ω) : ∃ z, 0 ≤ s → s ≤ t → t ≤ T → Link ν F s t u z := by
    by_cases h : 0 ≤ s ∧ s < t ∧ t ≤ T
    · obtain ⟨W,hw⟩ := make_reference dom hν hf h.1 (h.2.1.trans_le h.2.2) u
      refine ⟨W t,fun _ hst ht => ?_⟩
      simpa only [hw.start] using hw.leg s t le_rfl hst ht
    refine ⟨u,fun hs hst ht => ?_⟩
    have he := hst.eq_or_lt.resolve_right (fun he => h ⟨hs,he,ht⟩)
    rw [he,Link.zero]
  choose S hS using he
  exact ⟨S,fun s t hs hst ht u => hS _ _ _ hs hst ht⟩

variable {S : ℝ → ℝ → X Ω → X Ω}

theorem Evolves.trans (h : Evolves ν T F S) (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T) (u : X Ω) :
    S t r (S r s u) = S t s u := by
  rcases (hsr.trans hrt).eq_or_lt with he|he
  · have hr : r = s := le_antisymm (hrt.trans he.ge) hsr
    rw [hr,← Link.zero.mp (h s s hs le_rfl (he.le.trans ht) u)]
  obtain ⟨W,hw⟩ := make_reference dom hν hf hs (he.trans_le ht) u
  have ha (d : ℝ) (he : s ≤ d) (hd : d ≤ T) : S d s u = W d :=
    Link.unique dom hν hf hs he hd (h s d hs he hd u)
      (by simpa only [hw.start] using hw.leg s d le_rfl he hd)
  rw [ha r hsr (hrt.trans ht),ha t he.le ht]
  exact Link.unique dom hν hf (hs.trans hsr) hrt ht (h r t (hs.trans hsr) hrt ht _)
    (hw.leg r t hsr hrt ht)

variable {I : Type*} {l : Filter I} {b c : I → ℝ} {Y : I → X Ω}

/-- The upper and lower launch times are compared at their maximum.
The short first segment is controlled by the diagonal limit. -/
theorem Evolves.limit (h : Evolves ν T F S) (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hb : Tendsto b l (𝓝 s)) (hc : Tendsto c l (𝓝 t)) (hy : Tendsto Y l (𝓝 v))
    (hi : ∀ᶠ i in l, 0 ≤ b i ∧ b i ≤ c i ∧ c i ≤ T) :
    Tendsto (fun i => S (c i) (b i) (Y i)) l (𝓝 (S t s v)) := by
  have hT := hs.trans (hst.trans ht)
  rcases hst.eq_or_lt with rfl|hst
  · rw [← Link.zero.mp (h _ _ hs le_rfl ht v)]
    exact diagonal dom hν hT hf (hi.mono fun i h' =>
      ⟨h'.1,h'.2.1,h'.2.2,h _ _ h'.1 h'.2.1 h'.2.2 _⟩)
      (by simpa using hc.sub hb) hy
  obtain ⟨W,hw⟩ := make_reference dom hν hf hs (hst.trans_le ht) v
  obtain ⟨C,hC⟩ := hw.bound
  let r (i : I) := max (b i) s
  let X₀ (i : I) := S (r i) (b i) (Y i)
  have hr : Tendsto r l (𝓝 s) := by simpa [r] using hb.max (tendsto_const_nhds (x := s))
  have hsub : ∀ᶠ i in l, 0 ≤ b i ∧ r i ≤ c i ∧ c i ≤ T := by
    filter_upwards [hi,hc.eventually (lt_mem_nhds hst)] with i h hi
    exact ⟨h.1,max_le h.2.1 hi.le,h.2.2⟩
  have hx : Tendsto X₀ l (𝓝 v) := by
    apply diagonal (a := b) (b := r) dom hν hT hf _ (by simpa using hr.sub hb) hy
    filter_upwards [hsub] with i h'
    have h₁ : b i ≤ r i := le_max_left _ _
    have h₂ := h'.2.1.trans h'.2.2
    exact ⟨h'.1,h₁,h₂,h _ _ h'.1 h₁ h₂ _⟩
  have hw₁ : Tendsto (fun i => W (r i)) l (𝓝 v) := by
    rw [← hw.start]
    exact (hw.cont s (left_mem_Icc.mpr (hst.le.trans ht))).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hr,hsub.mono fun _ h => ⟨le_max_right _ _,h.2.1.trans h.2.2⟩⟩)
  have hw₂ : Tendsto (fun i => W (c i)) l (𝓝 (W t)) :=
    (hw.cont t ⟨hst.le,ht⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hc,hsub.mono fun _ h => ⟨(le_max_right _ _).trans h.2.1,h.2.2⟩⟩)
  have he : S t s v = W t := Link.unique dom hν hf hs hst.le ht (h _ _ hs hst.le ht v)
    (by simpa only [hw.start] using hw.leg s t le_rfl hst.le ht)
  rw [he]
  let f := curl Ω
  have hsmall : Tendsto (fun i => C * dist (f (X₀ i)) (f (W (r i)))^2) l (𝓝 0) := by
    simpa [Function.comp_def] using (((f.continuous.continuousAt.tendsto.comp hx).dist
      (f.continuous.continuousAt.tendsto.comp hw₁)).pow 2).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he' := half_pos hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (reconstruction dom.curl_bijective).toContinuousLinearMap.uniformContinuous _ he'
  filter_upwards [hsub,hsmall.eventually (gt_mem_nhds (sq_pos_of_pos hδ)),
    Metric.tendsto_nhds.mp hw₂ _ he'] with i hi' hh hh'
  have h₁ := le_max_right (b i) s
  have h₂ := hi'.2.1
  have h₃ := hi'.2.2
  have hu := hC _ _ h₁ h₂ h₃ _ _ (h _ _ (hs.trans h₁) h₂ h₃ (X₀ i))
  have hv := hd ((sq_lt_sq₀ dist_nonneg hδ.le).mp (hu.trans_lt hh))
  change dist (reconstruction dom.curl_bijective (curl Ω (S (c i) (r i) (S (r i) (b i) (Y i)))))
    (reconstruction dom.curl_bijective (curl Ω (W (c i)))) < ε/2 at hv
  rw [reconstruction_curl,reconstruction_curl,h.trans dom hν hf hi'.1 (le_max_left _ _) h₂ h₃] at hv
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hv hh').trans_eq (add_halves ε))

/-- Joint strong continuity, including the diagonal and both terminal faces. -/
theorem Evolves.joint (h : Evolves ν T F S) (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 τ) : ContinuousOn (fun p : ℝ × ℝ × X Ω => S p.2.1 p.1 p.2.2)
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T} := by
  intro p hp
  exact h.limit dom hν hf hp.1 hp.2.1 hp.2.2
    continuous_fst.continuousWithinAt.tendsto
    continuous_snd.fst.continuousWithinAt.tendsto
    continuous_snd.snd.continuousWithinAt.tendsto self_mem_nhdsWithin

end Planar.Interior.Multiple
