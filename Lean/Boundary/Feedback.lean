module
public import Boundary.CausalEnergy
public import Boundary.StrongDependence
public import Boundary.FreeEvolution
public import Boundary.TangentJet

/-!
# External force plus a time-dependent affine perturbation

The input to the homogeneous-wall solver is the prescribed force
plus a continuous term affine in a candidate vorticity. The time
projection only extends that candidate outside its closed interval.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped Topology

structure Feedback (Ω : Set Plane) (P : Type*) [TopologicalSpace P] where
  b : P → ℝ → H Ω
  L : P → ℝ → Scalar Ω →L[ℝ] H Ω
  cb : Continuous (fun y : P × ℝ => b y.1 y.2)
  cL : Continuous (fun y : P × ℝ => L y.1 y.2)

namespace Feedback
variable {Ω : Set Plane} {P : Type*} [TopologicalSpace P] {T : ℝ}
  (d : Feedback Ω P) (hT : 0 < T) (F : ℝ → H Ω)

def correction (p : P) (u : C(Icc (0:ℝ) T,Scalar Ω)) (t : ℝ) : H Ω :=
  d.b p t + d.L p t (u (projIcc 0 T hT.le t))

def input (p : P) (u : C(Icc (0:ℝ) T,Scalar Ω)) (t : ℝ) : H Ω :=
  F t + d.correction hT p u t

theorem continuous_correction (u : C(Icc (0:ℝ) T,Scalar Ω)) :
    Continuous (fun y : P × ℝ => d.correction hT y.1 u y.2) :=
  d.cb.add (d.cL.clm_apply (u.continuous.comp (continuous_projIcc.comp continuous_snd)))

theorem input_mem (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (p : P) (u : C(Icc (0:ℝ) T,Scalar Ω)) :
    MemLp (d.input hT F p u) 2 (volume.restrict (Icc 0 T)) := by
  have hc : Continuous (d.correction hT p u) :=
    (d.continuous_correction hT u).comp (continuous_const.prodMk continuous_id)
  exact hf.add ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc))

end Feedback
end LocalizedBoundary
