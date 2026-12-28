module
public import SingleControl.TorusPointsValues

/-! # Independent values from localized periodic vorticity with four vanishing moments -/
@[expose] public noncomputable section
namespace SingleControl.TorusPoints
open Set Filter MeasureTheory FlowAnalysis
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenHessianSingularity
open scoped Topology ContDiff
local notation "ℙ" => ℝ × ℝ
variable {ι : Type} [Fintype ι] {x e : ι → ℙ} {O : Set ℙ}

open ZeroMeanTests GreenLerayProjection GlobalVectorCalculus LocalCoreTransport
open Planar.Interior
open RealSmoothSobolev (SmoothField smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open ControlFoundations.AdjointScalar (curl)
variable {w : ℙ → ℙ} {f g : ℙ → ℝ}

open LocalizedBoundary


/-- On the unit torus the control patch may contain some or all observation points. -/
theorem interpolation (ho : IsOpen O) (hn : O.Nonempty)
    (hx : Function.Injective (toTorus ∘ x)) (y : ι → ℙ) : Realizes O x y := by
  apply (Separation.mem_iff_all_annihilators_vanish (values O x)
    (values O x).closed_of_finiteDimensional y).mpr
  intro L hL
  obtain ⟨e,he⟩ := dual L
  have hn' := ((countable x).dense_compl ℝ).inter_open_nonempty O ho hn
  have zero : ∀ i, e i = 0 := by
    apply annihilator (ho.inter (opened x)) hn' inter_subset_right hx
    intro f hf hz d
    have hm : Realizes (O ∩ (removed x)ᶜ) x (fun i => projectedField (load f d) (x i)) :=
      corrected (ho.inter (opened x)) hn' inter_subset_right
        (hf.1.smul contDiff_const) hf.2.1.smul_right ((load_sub f d).trans hf.2.2)
        (by simp [load,integral_mul_const,hz]) (by simp [load,integral_mul_const,hz])
    obtain ⟨U,g,hU,ha,hg,hb,hc,hd⟩ := hm
    rw [← he]
    exact hL _ ⟨U,g,hU,ha,⟨hg.1,hg.2.1,hg.2.2.trans inter_subset_left⟩,hb,hc,hd⟩
  rw [he]
  simp [zero,GreenLogarithm.dot]

end SingleControl.TorusPoints

