module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ProjectedFlowAccessibility
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-!
# A genuine localized smooth cutoff and a complete visiting return schedule

A compact planar bump is periodized and descended to the quotient. Composing
with a smooth plateau function yields a cutoff in [0,1], equal to one on a
nonempty open set, with topological support in the prescribed control region.
The actual projected-source flows then give a return schedule whose visiting
weight has a uniform strictly positive lower bound.
-/

noncomputable section

namespace FlowAnalysis.LocalizedVisitingCutoff

open Set Real Periodization LocalTorusForcing TorusFourier
open ProjectedFlowAccessibility
open scoped Topology

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem exists_localized_smooth_cutoff {ω : Set Torus}
    (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ χ : C(Torus, ℝ), ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => χ (toTorus p)) ∧
      tsupport χ ⊆ ω ∧ (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧
      ∃ O : Set Torus, IsOpen O ∧ O.Nonempty ∧ O ⊆ ω ∧ ∀ q ∈ O, χ q = 1 := by
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨p₀, rfl⟩ := toTorus_surjective q₀
  obtain ⟨f, hs, hc, hf, hfr, hfone⟩ :=
    exists_contDiff_tsupport_subset ((hω.preimage toTorus_continuous).mem_nhds hq₀)
  have hfn (p : Plane) : 0 ≤ f p := (hfr (mem_range_self p)).1
  have hg := contDiff_periodize zero_lt_one hc hf
  let ψ : C(Torus, ℝ) := descendPeriodic (periodize 1 f)
    (periodize_unit_periodic_first f) (periodize_unit_periodic_second f) hg.continuous
  have hψp (p : Plane) : ψ (toTorus p) = periodize 1 f p := rfl
  have hψs : tsupport ψ ⊆ toTorus '' tsupport f := by
    apply closure_minimal _ (hc.image toTorus_continuous).isClosed
    intro q hq
    by_contra hn
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    have hz (n : Lattice) : f (p + shift 1 n) = 0 := by
      by_contra hh
      exact hn ⟨p + shift 1 n, subset_tsupport f hh, toTorus_shift p n⟩
    apply hq
    change periodize 1 f p = 0
    simp only [periodize, hz, finsum_zero]
  have hψω : tsupport ψ ⊆ ω := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hψs hq
    exact hs hp
  have hψone : 1 ≤ ψ (toTorus p₀) := by
    have h := single_le_finsum (0 : Lattice)
      (finite_support_periodization zero_lt_one hc p₀) (fun n => hfn (p₀ + shift 1 n))
    simpa only [hψp, periodize, shift, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
      mul_zero, Prod.mk_zero_zero, add_zero, hfone] using h
  let χ : C(Torus, ℝ) :=
    ⟨fun q => smoothTransition (2 * ψ q),
      (smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp
        (continuous_const.mul ψ.continuous)⟩
  have hχs : tsupport χ ⊆ tsupport ψ := by
    apply closure_mono
    intro q hq
    by_contra hn
    have hz : ψ q = 0 := by simpa only [Function.mem_support, not_not] using hn
    apply hq
    change smoothTransition (2 * ψ q) = 0
    rw [hz, mul_zero, smoothTransition.zero]
  refine ⟨χ, ?_, hχs.trans hψω,
    fun q => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    {q | 1 / 2 < ψ q}, isOpen_lt continuous_const ψ.continuous,
    ⟨toTorus p₀, by dsimp; linarith⟩, ?_, ?_⟩
  · exact smoothTransition.contDiff.comp (contDiff_const.mul hg)
  · intro q hq
    apply hψω
    apply subset_tsupport
    change ψ q ≠ 0
    have hh : 1 / 2 < ψ q := hq
    linarith
  · intro q hq
    apply smoothTransition.one_of_one_le
    have hh : 1 / 2 < ψ q := hq
    linarith

/-- Every cutoff and autonomous flow used in this statement is constructed
from the nonempty open control region. The finite list of source words,
return endpoints, and positive denominator are all conclusions. -/
theorem exists_localized_return_schedule {ω : Set Torus}
    (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ χ : C(Torus, ℝ), ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => χ (toTorus p)) ∧
      tsupport χ ⊆ ω ∧ (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧
      ∃ words : List (List (SmoothFlowWords.Letter (LocalizedProjectedSpanning.Source ω))),
        ∃ δ : ℝ, 0 < δ ∧
        (∀ q, SmoothFlowWords.unitTrajectory family (VisitingLoops.concatenateLoops words) 0 q = q) ∧
        (∀ q, SmoothFlowWords.unitTrajectory family (VisitingLoops.concatenateLoops words) 1 q = q) ∧
        ∀ q, δ ≤ VisitingWeight.weight
          (SmoothFlowWords.unitTrajectory family (VisitingLoops.concatenateLoops words))
          (SmoothFlowWords.visitingWindow (VisitingLoops.concatenateLoops words)) χ q := by
  obtain ⟨χ, hχs, hχω, hχn, O, hO, hOn, _, hχone⟩ :=
    exists_localized_smooth_cutoff hω hne
  obtain ⟨words, δ, hδ, hzero, hone, hweight⟩ :=
    exists_return_schedule hω hne O hO hOn χ χ.continuous (fun q => (hχn q).1) hχone
  exact ⟨χ, hχs, hχω, hχn, words, δ, hδ, hzero, hone, hweight⟩

end FlowAnalysis.LocalizedVisitingCutoff

end
