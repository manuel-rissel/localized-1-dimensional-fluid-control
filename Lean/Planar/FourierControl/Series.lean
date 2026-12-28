module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Characters

/-! # Writing Sobolev truncations as finite sums of real phases -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open SmoothFourierSynthesis RealSobolevDensity SobolevSmoothReconstruction

def part (j : Frequency) (z : Coefficient) : SmoothField :=
  cosine (pair j) ((z 0).re,(z 1).re) - sine (pair j) ((z 0).im,(z 1).im)

theorem part_apply (j : Frequency) (z : Coefficient) (p : FourierInteraction.Plane) :
    (part j z).val p =
      ((z 0 * character j p).re,(z 1 * character j p).re) := by
  change (cosine (pair j) ((z 0).re,(z 1).re)).val p -
    (sine (pair j) ((z 0).im,(z 1).im)).val p = _
  rw [cosine_apply,sine_apply,character_parts]
  ext <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

theorem series_component (S : Finset Frequency) (u : TorusL2) (i : Fin 2) (p : FourierInteraction.Plane) :
    TorusSmooth.pullback
      (smoothRepresentative (truncateL2 S u) (fun n => truncateL2_hasOrder n S u) i).val p =
      ∑ j ∈ S, fourier u j i * character j p := by
  rw [smoothRepresentative,smoothSeries_pullback,planarSeries]
  rw [tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl (fun j hj => by
      simp only [truncateL2_fourier,ite_eq_left hj])
  · intro j hj
    simp only [truncateL2_fourier,ite_eq_right hj,PiLp.zero_apply,zero_mul]

theorem eval_sum (S : Finset Frequency) (F : Frequency → SmoothField) (p : FourierInteraction.Plane) :
    (∑ j ∈ S, F j).val p = ∑ j ∈ S, (F j).val p := by
  exact map_sum ((LinearMap.proj p).comp RealSmoothSobolev.smoothFields.subtype) F S

/-- A finite symmetric Fourier projection, expressed in real smooth fields. -/
theorem approximation_sum (S : Finset Frequency) (u : TorusL2) :
    smoothApproximation S u = ∑ j ∈ symmetricSet S, part j (fourier u j) := by
  apply Subtype.ext
  funext p
  rw [eval_sum]
  change physicalRepresentative (truncateL2 (symmetricSet S) u) _ p = _
  simp only [physicalRepresentative,series_component,Complex.re_sum,part_apply]
  exact Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])

end Planar.FourierControl
