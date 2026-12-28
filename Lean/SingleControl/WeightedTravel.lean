module
public import SingleControl.Travel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Repeated passages with the weighted harmonic stream of the inlet -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ U : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {φ : ℝ → ℝ} {Y : H Ω} {ν : ℝ}

open Metric

open SingleControl.Chart
theorem Weighted.source {g : Switched.Stream} (hg : Weighted p φ g)
    (Z : Extension.Flow (closure Ω) (-g.ψ)) : Z.Z ∈ sources Ω (inlet c) := by
  let s : Switched.Stream := ⟨-g.ψ,g.smooth.neg⟩
  refine ⟨s,?_,?_,fun y hy => Z.agree y hy⟩
  · intro y hy
    have h : planarLap g.ψ y = 0 := hg.1 y hy
    have he : fderiv ℝ (-g.ψ) = -fderiv ℝ g.ψ := by
      funext z
      exact fderiv_neg
    change planarLap (-g.ψ) y = 0
    unfold planarLap at *
    rw [he,fderiv_neg]
    simpa only [neg_apply,← neg_add,neg_eq_zero,neg_zero] using
      (congrArg Neg.neg h)
  · intro x hx hx'
    change -g.ψ x = 0
    rw [hg.2.2 x hx (fun hy => hx' (image_mono Ioo_subset_Icc_self hy)),neg_zero]

variable (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
  (hd : c.Aligned d) {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
  (j : @TraceLifts (Wall.pair p hφ hne) _ _ d w)

include hd in
theorem weighted_travel (dom : Domain Ω Γ) (hy : ProfileLift p Y) (v : Cut.OutwardLift p Y)
    {w₀ : @HarmonicLifts p.gates _ _ d} (j₀ : @TraceLifts p.gates _ _ d w₀)
    (hν : 0 < ν) :
    letI : GatePair := Wall.pair p hφ hne
    ∃ g : Switched.Stream, Weighted p φ g ∧
      ∃ Z : Extension.Flow (closure Ω) (-g.ψ), Z.Z ∈ sources Ω (inlet c) ∧
        PairReady v.inward Z (pushRun j ν (2/3))
          (@pullRun Ω (frontier Ω) p.gates d w₀ j₀ ν) (inlet c) := by
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨g,hg,Z,hz⟩ := pair_moves hφ hne hd j dom hy v j₀ hν
  refine ⟨g,hg,Z,hg.source Z,?_⟩
  intro R hR U hU hi r hr θ hθ
  obtain ⟨hpos,hneg⟩ := hz R hR
  filter_upwards [(hneg U hU hi r hr).ready hν hθ,self_mem_nhdsWithin] with σ hs hσ
  have hp : 0 < σ := hσ
  refine ⟨hs,?_⟩
  let pa₀ : GatePair := p.gates
  intro T P hp a b ha hb ht M hm N
  exact hpos.ready (I := frontier Ω ∩ U) (d := r) hν (show 0 < θ*σ^3 by positivity) σ hp ha hb ht M hm N

end SingleControl.Reversal
