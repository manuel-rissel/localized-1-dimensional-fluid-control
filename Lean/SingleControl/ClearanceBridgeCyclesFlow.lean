module
public import SingleControl.ClearanceBridgeCyclesApprox
public import SingleControl.ClearanceBridgeCyclesLink

/-! # Passing generator estimates to the backward cleared motion -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Playback
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {M : ℝ} {g : Extension.Flow K ψ}
    {B : Extension.Flow (closure Ω) χ}


variable {L : ℝ} {x : Plane}


open SingleControl.Signed (inlet_closed common_lip tracks_before safe_interval through)
open Metric

theorem Approx.flow {φ : ℝ → ℝ} (h : Approx dom c Y φ g.Z t)
    (hg : g.Z ∈ SingleControl.Chart.sources Ω E)
    (hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ E))
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c) (he : 0 < ε) :
    ∃ χ : Plane → ℝ, ∃ B : Extension.Flow (closure Ω) χ, ∃ r > 0,
      B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ Runs dom c Y φ B r ∧
      ∀ x ∈ C, (∀ b, |b| ≤ r → B.Φ b x ∉ inlet c) ∧ dist (B.Φ (-r) x) (g.Φ t x) < ε := by
  let P := joint g '' (Icc (-|t|) |t| ×ˢ C)
  have hP : IsCompact P := (isCompact_Icc.prod hc).image g.joint.continuous
  have hx : P ⊆ (inlet c)ᶜ := by
    rintro _ ⟨⟨b,x⟩,⟨hb,hx⟩,rfl⟩
    exact hs x hx b (abs_le.mpr hb)
  obtain ⟨δ,hδ,hδ'⟩ := hP.exists_thickening_subset_open (inlet_closed c).isOpen_compl hx
  obtain ⟨M,h⟩ := h
  obtain ⟨L,hL⟩ := common_lip dom g t
  have ht : Tendsto (fun r => gronwallBound 0 L (r*M) 1) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h₀ := (gronwallBound_continuous_ε 0 L 1).comp
      (continuous_id.mul continuous_const : Continuous (fun r : ℝ => r*M))
    simpa only [Function.comp_def,Pi.mul_apply,id_eq,zero_mul,gronwallBound_ε0_δ0] using
      (h₀.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨r,hr,hsmall⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds (lt_min hδ he)))).exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨χ,B,hB,hplay,hb⟩ := h r hr
  refine ⟨χ,B,r,hr,hB,hplay,?_⟩
  intro x hxc
  have hh {a : ℝ} := tracks_before (g := g) (B := B) (a := a) dom hg hd hB hL hb (hi hxc) (hs x hxc)
  have hsafe : ∀ b : ℝ, |b| ≤ r → B.Φ b x ∉ inlet c := by
    apply safe_interval hr
    intro a ha h
    have hav : |a*t| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha
    have hmem : g.Φ (a*t) x ∈ P := ⟨(a*t,x),⟨abs_le.mp hav,hxc⟩,rfl⟩
    exact hδ' (mem_thickening_iff.mpr ⟨_,hmem,(hh ha h).trans_lt h₁⟩)
  refine ⟨hsafe,?_⟩
  have h := hh (a := 1) (by simp) (fun b h => hsafe b (by
    rw [one_mul,abs_neg,abs_of_pos (show 0 < r from hr)] at h
    exact h.le))
  simpa only [one_mul] using h.trans_lt h₂

variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

theorem Approx.approximate (g : Extension.Flow K ψ)
    (h : Approx dom c Y φ g.Z t) (hg : g.Z ∈ SingleControl.Chart.sources Ω E)
    (hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ E))
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) (he : 0 < ε) :
    ∃ v : Cut.Passage Ω, Link dom c Y φ l v ∧ v.active = l.active ∧
      ∀ x ∈ l.active, dist (v.back x) (g.Φ t (l.back x)) < ε := by
  obtain ⟨χ,B,r,hr,hB,hplay,hclose⟩ := h.flow (g := g) hg hd hc hi hs he
  have hmove : Moves (SingleControl.Chart.sources Ω (inlet c)) (inlet c)ᶜ C (B.Φ (-r)) :=
    .flow B hB (-r) fun x hx b hb => (hclose _ hx).1 b (by
      rwa [abs_neg,abs_of_pos hr] at hb)
  let v := through dom (disjoint_compl_left.mono_right inter_subset_right) l hm hmove
  have hs' (b) (hb : b ∈ Icc 0 r) (x) (hx : x ∈ C) : B.Φ (-b) x ∉ inlet c :=
    (hclose _ hx).1 _ (by rw [abs_neg,abs_of_nonneg hb.1]; exact hb.2)
  exact ⟨v,hplay C hc hs' l v rfl (fun _ _ => rfl) hm,rfl,fun _ hx => (hclose _ (hm hx)).2⟩


end SingleControl.ClearanceBridge.Playback
