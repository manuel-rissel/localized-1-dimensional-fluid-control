module
public import SingleControl.InletWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One positive passage with the manuscript's weighted harmonic field -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ U : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {φ : ℝ → ℝ} {Y : H Ω} {ν : ℝ}
local notation "μ" => volume.restrict Ω

def inlet (c : Arcs Ω Γ) := c.ξ '' Icc 0 c.L

theorem inlet_on_wall (dom : Domain Ω Γ) (c : Arcs Ω Γ) : inlet c ⊆ frontier Ω := by
  rintro _ ⟨s,hs,rfl⟩
  exact c.frontier_mem dom (Or.inl hs)

theorem inlet_nonempty (c : Arcs Ω Γ) : (inlet c).Nonempty :=
  (nonempty_Icc.mpr c.pos.le).image _

variable (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
  (hd : c.Aligned d) {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
  (j : @TraceLifts (Wall.pair p hφ hne) _ _ d w)

include hd in
theorem trace_support :
    closure (frontier Ω ∩ Function.support (fieldTrace p hφ hne j)) ⊆ inlet c :=
  closure_minimal ((on_inlet hφ hne hd p j).trans (image_mono Ioo_subset_Icc_self))
    (isCompact_Icc.image c.smooth.continuous).isClosed

include hd in
theorem forward_moment (dom : Domain Ω Γ) (hy : ProfileLift p Y) (v : Cut.OutwardLift p Y)
    (hν : 0 < ν) :
    letI : GatePair := Wall.pair p hφ hne
    ∃ g : Switched.Stream, Weighted p φ g ∧
      ∀ U : Set Plane, IsOpen U → inlet c ⊆ U → ∀ d₀ > 0, ∀ ε > 0,
      ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ B : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ b ≥ δ, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 b)) →
      ∀ x : X Ω, (∃ s : Forward j ν (2/3) σ b δ F x, s.graphBound) ∧
        (‖curl Ω x‖^2 + Cut.tail ν b δ F ≤ B →
        ∀ s : Forward j ν (2/3) σ b δ F x, s.graphBound →
        ∃ (D : Drift Ω) (z : ℝ → Scalar Ω) (G : ℝ → H Ω) (e : ℝ → ℝ),
          Represents s D ∧ WeakDirichlet ν b 1 δ F D z G ∧ z 0 = curl Ω x ∧
          Passage w.mean.dom v.inward (fieldTrace p hφ hne j) σ (δ*ν) D (injected s z) e ∧
          ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ y ∂μ, d₀ ≤ Metric.infDist y (frontier Ω ∩ U) →
            |total s t y - z t y| ≤ ε ∧
            dist (curlVelocity w.mean.dom (injected s z t) y)
              ((-(σ^2 * moment t)) • turn (gradient g.ψ y)) ≤ σ^2*ε) := by
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨ρ,g,hρ,hg,hw,hon⟩ := weight_extension hφ hne hd j dom v
  refine ⟨g,hg,?_⟩
  intro U hU hi d₀ hd₀ ε hε
  have hn : (frontier Ω ∩ U).Nonempty := (inlet_nonempty c).mono
    (subset_inter (inlet_on_wall dom c) hi)
  have hl : ∀ x ∈ Ω, planarLap g.ψ x = 0 := hg.1
  exact segment_limit (common_lift hφ hne hd j dom hy v) hν inter_subset_left hn
    hU (Subset.refl _) ((trace_support hφ hne hd j).trans hi) hρ hon g.smooth hl hw hd₀ hε

end SingleControl.Reversal
