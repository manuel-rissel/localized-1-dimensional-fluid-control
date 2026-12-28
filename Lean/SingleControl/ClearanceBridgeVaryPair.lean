module
public import SingleControl.ClearanceBridgeVarySchedule

/-! # A uniform repeated-pair comparison for every inlet source -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Metric SingleControl.Cone.Rough Planar.ArcControl
variable {Ω Γ U : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {φ : ℝ → ℝ} {Y : H Ω} {ν : ℝ}
def UniformPair {K K' : Set Plane} {u v : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    (G J : ℝ → RunLeg Ω) (E : Set Plane) : Prop :=
  ∀ R : ℝ, Ω ⊆ closedBall (0:Plane) R →
    ∀ U : Set Plane, IsOpen U → E ⊆ U → ∀ d > 0, ∀ θ > 0,
      ∀ᶠ hi : ℝ in 𝓝[>] 0, ∀ lo > 0,
        ReadyRange G (frontier Ω ∩ U) R d (posPath Y Z) lo hi (θ*hi^3) ∧
        ReturnReadyRange J (frontier Ω ∩ U) R d (negPath Y) lo hi (θ*hi^3)

variable (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
  (hd : c.Aligned d) {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
  (j : @TraceLifts (Wall.pair p hφ hne) _ _ d w)

include hd in
theorem uniform_weighted (dom : Domain Ω Γ) (hy : ProfileLift p Y) (v : Cut.OutwardLift p Y)
    {w₀ : @HarmonicLifts p.gates _ _ d} (j₀ : @TraceLifts p.gates _ _ d w₀)
    (hν : 0 < ν) :
    letI : GatePair := Wall.pair p hφ hne
    ∃ g : Switched.Stream, Weighted p φ g ∧
      ∃ Z : Extension.Flow (closure Ω) (-g.ψ),
      Z.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧
        UniformPair v.inward Z (pushRun j ν (2/3))
          (@pullRun Ω (frontier Ω) p.gates d w₀ j₀ ν) (inlet c) := by
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨ρ,g,hρ,hg,hw,hon⟩ := weight_extension hφ hne hd j dom v
  obtain ⟨Z⟩ := Extension.exists_extension dom.bounded.closure (-g.ψ) g.smooth.neg
  refine ⟨g,hg,Z,hg.source Z,?_⟩
  intro R hR
  have hret := @pull Ω (frontier Ω) v.stream R p.gates d w₀ j₀ ν v.inward (return_lift dom hy v hd j₀) hν hR
  intro U hU hi r hr
  have hn : (frontier Ω ∩ U).Nonempty := (inlet_nonempty c).mono
    (subset_inter (inlet_on_wall dom c) hi)
  have hl : ∀ x ∈ Ω, planarLap g.ψ x = 0 := hg.1
  have hfor := push (common_lift hφ hne hd j dom hy v) hν inter_subset_left hn hU
    (Subset.refl _) ((trace_support hφ hne hd j).trans hi) hρ hon g.smooth hl hw Z hr hR
  intro θ hθ
  filter_upwards [hfor.ready hν hθ,Ioo_mem_nhdsGT zero_lt_one] with sig h hsig
  intro lo hlo
  have hp := hsig.1
  let pa₀ : GatePair := p.gates
  exact ⟨h lo hlo,hret.ready hν (by positivity) hlo hsig.2.le⟩

end SingleControl.ClearanceBridge.Vary
