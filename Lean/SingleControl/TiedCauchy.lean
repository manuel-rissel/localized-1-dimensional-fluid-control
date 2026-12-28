module
public import SingleControl.TiedData
public import SingleControl.SeparatePatch

/-! # Uniqueness from zero Cauchy data on a physical inlet interval -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

open FlowAnalysis.PlanarHarmonic

variable {a b : ℝ} {f : Plane → ℝ}

theorem harmonic_eq {g : Switched.Stream} (hg : g.Harmonic Ω) :
    ∀ x ∈ Ω, coordinateLaplacian g.ψ x = 0 := by
  intro x hx
  simp only [coordinateLaplacian,iteratedFDeriv_two_apply]
  exact hg _ hx

/-- With zero Dirichlet and normal traces on an open interval, the
function vanishes on the closed domain, including the rest of the wall. -/
theorem zero_of_traces (dom : Domain Ω Γ) (hab : a < b) (hi : Ioo a b ⊆ Ioo 0 c.L)
    (hf : ContDiff ℝ ∞ f) (hh : ∀ x ∈ Ω, coordinateLaplacian f x = 0)
    (hz : ∀ t ∈ Ioo a b, f (c.ξ t) = 0)
    (hd : ∀ t ∈ Ioo a b, wallD c f t = 0) : EqOn f 0 (closure Ω) := by
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hab
  let R : Rigid := ⟨1,0,0,by simp⟩
  have hR (t : ℝ) (_ : t ∈ Ioo a b) :
      R.act (c.ξ t) = c.ξ (t+0) ∧ R.linear ((inlet c).normal t) = (inlet c).normal (t+0) := by
    simp [R,Rigid.act,Rigid.linear]
  obtain ⟨D,_,ho,hc,hx,_,⟨E,he,hn,ho'⟩,hw,_⟩ :=
    crossing_domain dom hs hi (d := 0) (fun t ht => by simpa using hi ht) hR
  have : SimplyConnectedSpace Ω := dom.simplyConnected
  have hp : IsPathConnected Ω := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  refine EqOn.closure ?_ hf.continuous continuous_const
  apply cauchy_zero dom dom.isOpen hp.isConnected.isPreconnected (Subset.rfl) ho hc hx he hn ho' hf
  · exact fun x hx => hh x (hx.elim id fun h => h.1)
  intro x hx'
  obtain ⟨t,ht,rfl⟩ := hw hx'
  refine ⟨hz _ ht,wall_derivative_zero hi hf hz ht ?_⟩
  simpa only [wallD,map_neg,neg_eq_zero] using hd t ht

theorem detects (dom : Domain Ω Γ) (hab : a < b) (hi : Ioo a b ⊆ Ioo 0 c.L)
    {g : Switched.Stream} (hg : g.Harmonic Ω)
    (hz : ∀ t ∈ Ioo a b, g.ψ (c.ξ t) = 0)
    {x : ℝ} (hx : x ∈ Ioo 0 c.L) (hne : g.ψ (c.ξ x) ≠ 0) :
    ∃ t ∈ Ioo a b, wallD c g.ψ t ≠ 0 := by
  by_contra! hn
  exact hne (zero_of_traces dom hab hi g.smooth (harmonic_eq hg) hz hn
    (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self hx))).1)

end SingleControl.Tied
