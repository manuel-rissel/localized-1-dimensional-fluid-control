module
public import SingleControl.TorusStressMoments

/-! # Local stresses in both periodic Sobolev spaces -/

@[expose] public noncomputable section
namespace SingleControl.TorusStress
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis ControlFoundations Planar.TorusCriterion
open Planar.FourierControl hiding disk Supported
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open TorusSobolev (Sobolev)
open ControlFoundations.SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted)
open Planar.Interior Shifts Moments WallEvolution
open LocalTorusForcing (toTorus)
open TwoDisk (Supported conv)
open scoped Topology ContDiff InnerProductSpace
attribute [local irreducible] TorusSobolev.HasOrder
variable {D O : Set Spatial.Plane} {z : Spatial.Plane} {r : ℝ}
  {u : Spatial.Plane → Spatial.Plane} {A : Submodule ℝ H1}
  {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

/-- The three tests of Lemma 6.1, with the two equivalent formulations
of its last assertion. The radius is measured in the unit cell. -/
theorem local_stresses (hm : m ≤ 1) (hr : 0 < r) (hs : 2*r < 1)
    (hc : IsClosed (E : Set (Sobolev (m:ℝ)))) (z : Spatial.Plane) :
    let M := admissible (flat z hr hs) hm E
    (Convections E (disk z r) ↔ Stresses M) ∧ (Stresses M ↔ MomentsZero M) ∧
      (MomentsZero M ↔ Polynomials M) := by
  let h := flat z hr hs
  have dom := auxiliary_domain z hr
  have hf := InteriorBridge.local_stresses dom hr (z := z) Subset.rfl
    (pull h) (closed_lifted hc hm)
  have hx := stresses_iff (E := E) h hm dom
  have hy := moments_iff (E := E) h hm dom
  have hz := polynomial_iff (E := E) h hm dom
  exact ⟨(convection_iff hm hr hs).trans (hf.1.trans hx.symm),
    hx.trans (hf.2.1.trans hy.symm),hy.trans (hf.2.2.trans hz.symm)⟩

end SingleControl.TorusStress
