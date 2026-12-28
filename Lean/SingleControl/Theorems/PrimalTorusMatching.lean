module
public import SingleControl.Theorems.PrimalTorusHypothesis
public import SingleControl.Theorems.SequenceMatching
import Mathlib.Topology.Order.IsLUB

/-! # Nonlinear matching through Proposition 3.3 on a prescribed-mean fibre -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open ControlFoundations.SobolevObservations (forget)
open Planar.FiniteControls (total Signals energy_data)
open Planar.Periodic (V)
open Planar.TorusCriterion (spanFamily)
open Planar.FourierControl (LocallySaturating)
open SingleControl.Periodic.Sequence
open scoped ContDiff Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {ι : Type} [Fintype ι] {g : ι → SmoothField}
  {r k : ℕ} {ν T ε : ℝ} {x : L2} {f : ℝ → L2}

/-- The chosen sequence is fixed independently of the tolerance and the
compact family of terminal tests. -/
theorem along_of_all {G : ι → C(Torus,Plane)} {m : ℕ} (hT : 0 < T)
    (h : Planar.Approximation.Periodic.Hypothesis G m ν T x f) : Along G m ν T x f := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictMono_tendsto' hT
  exact ⟨u,ht,fun n => ⟨hu n,Planar.Approximation.Periodic.hypothesis_iff_sup.mp h (u n) (hu n)⟩⟩

/-- Compactly supported scalar transport and the uniform increment rule
supply the sequence hypothesis at the requested final order. -/
theorem match_family (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hl : LocallySaturating (spanFamily g))
    (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    {U : Set (V r)} (hU : U ∈ 𝓝 v) (F : V r → Fin k → ℝ)
    (hF : ContDiffOn ℝ 1 F U)
    (hs : ∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ F v w = y)
    (hε : 0 < ε) :
    ∃ α : ι → ℝ → ℝ, Signals T α ∧
      ∃ u : ℝ → L2, Solution ν T x (total f (fun i => representativeField (g i)) α) u ∧
        ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧ hsNorm r (u T - forget r v.val) < ε ∧
          F y = F v := by
  let A : Planar.FixedMean.Data (fun i => representativeField (g i)) ν T f :=
    ⟨hν,hT,energy_data hf,hr,fun i => Planar.FiniteControls.mean_representative (hz i)⟩
  have hu := uniform_hypothesis hg hz hl A hx (le_max_left 1 r)
  exact write_nonlinear hν hT hx hf hr A.zero (along_of_all hT hu) v hv hU F hF hs hε

end SingleControl.Theorems.PrimalTorus
