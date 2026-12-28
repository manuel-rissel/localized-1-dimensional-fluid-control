module
public import SingleControl.SignedSafe

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A signed harmonic motion as a limit of positive weighted passages -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {M : ℝ} {g : Extension.Flow K ψ}
    {B : Extension.Flow (closure Ω) χ}


variable {L : ℝ} {x : Plane}


theorem patch_disjoint (hp : Patch dom p Y E) :
    Disjoint (inlet c)ᶜ (frontier Ω ∩ E) :=
  disjoint_compl_left.mono_right (hp.1.trans (image_mono Ioo_subset_Icc_self))


/-- The rescaled generator differs from the desired signed one by
an error linear in the small positive running time. -/
def Approximable (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (Z : Plane → Plane) (t : ℝ) :=
  ∃ M : ℝ, ∀ r : ℝ, 0 < r → ∃ χ : Plane → ℝ, ∃ B : Extension.Flow (closure Ω) χ,
    B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ Played dom c Y φ B r ∧
    ∀ x ∈ closure Ω, ‖(-r) • B.Z x - t • Z x‖ ≤ r*M

theorem Approximable.flow {φ : ℝ → ℝ} (h : Approximable dom c Y φ g.Z t)
    (hg : g.Z ∈ SingleControl.Chart.sources Ω E)
    (hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ E))
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c) (he : 0 < ε) :
    ∃ χ : Plane → ℝ, ∃ B : Extension.Flow (closure Ω) χ, ∃ r > 0,
      B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ Played dom c Y φ B r ∧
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

theorem signed_flow (hw : WeightedControl dom p Y p.u) (hl : LocalTraces dom c Y p.u)
    (hp : Patch dom p Y E) (hg : g.Z ∈ SingleControl.Chart.sources Ω E)
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c) (he : 0 < ε) :
    ∃ χ : Plane → ℝ, ∃ B : Extension.Flow (closure Ω) χ, ∃ r > 0,
      B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ Played dom c Y p.u B r ∧
      ∀ x ∈ C, (∀ b, |b| ≤ r → B.Φ b x ∉ inlet c) ∧ dist (B.Φ (-r) x) (g.Φ t x) < ε := by
  obtain ⟨f,hf,M,_,hm⟩ := baseline hw hl
  have h : Approximable dom c Y p.u g.Z t := ⟨M,fun _ hr => perturb hw hp hf hm hg t hr⟩
  exact h.flow hg (patch_disjoint hp) hc hi hs he

end SingleControl.Signed
