module
public import SingleControl.ForwardMove
public import SingleControl.ReturnMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two nonlinear passages with opposite clocks and the same normal field -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ U : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {φ : ℝ → ℝ} {Y : H Ω} {ν : ℝ}
local notation "μ" => volume.restrict Ω

open Metric

theorem return_lift (dom : Domain Ω Γ) (hy : ProfileLift p Y)
    (v : Cut.OutwardLift p Y) (hd : c.Aligned d)
    {w : @HarmonicLifts p.gates _ _ d} (j : @TraceLifts p.gates _ _ d w) :
    @Aligns Ω (frontier Ω) v.stream p.gates d w j v.inward := by
  let pa : GatePair := p.gates
  have he : ⇑Y =ᵐ[μ] ⇑(Cut.normalLift j) := by rw [Cut.same_lift dom hy hd j]
  filter_upwards [he,v.signed] with y hy' hv
  rw [v.inward_eq,Pi.neg_apply,show vector (-v.Z y) = -vector (v.Z y) from map_neg vectorEquiv _,
    ← hv,hy']

variable (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
  (hd : c.Aligned d) {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
  (j : @TraceLifts (Wall.pair p hφ hne) _ _ d w)

include hd in
theorem pair_moves (dom : Domain Ω Γ) (hy : ProfileLift p Y) (v : Cut.OutwardLift p Y)
    {w₀ : @HarmonicLifts p.gates _ _ d} (j₀ : @TraceLifts p.gates _ _ d w₀)
    (hν : 0 < ν) :
    letI : GatePair := Wall.pair p hφ hne
    ∃ g : Switched.Stream, Weighted p φ g ∧
      ∃ Z : Extension.Flow (closure Ω) (-g.ψ),
      ∀ R : ℝ, Ω ⊆ closedBall (0:Plane) R →
        @Negative Ω (frontier Ω) v.stream p.gates d w₀ j₀ v.inward ν R ∧
        ∀ U : Set Plane, IsOpen U → inlet c ⊆ U → ∀ r > 0,
          Positive j v.inward Z ν (2/3) R r (frontier Ω ∩ U) := by
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨ρ,g,hρ,hg,hw,hon⟩ := weight_extension hφ hne hd j dom v
  obtain ⟨Z⟩ := Extension.exists_extension dom.bounded.closure (-g.ψ) g.smooth.neg
  refine ⟨g,hg,Z,?_⟩
  intro R hR
  refine ⟨@negative Ω (frontier Ω) v.stream R p.gates d w₀ j₀ ν v.inward (return_lift dom hy v hd j₀) hν hR,?_⟩
  intro U hU hi r hr
  have hn : (frontier Ω ∩ U).Nonempty := (inlet_nonempty c).mono
    (subset_inter (inlet_on_wall dom c) hi)
  have hl : ∀ x ∈ Ω, planarLap g.ψ x = 0 := hg.1
  exact positive (common_lift hφ hne hd j dom hy v) hν inter_subset_left hn hU
    (Subset.refl _) ((trace_support hφ hne hd j).trans hi) hρ hon g.smooth hl hw Z hr hR

end SingleControl.Reversal
