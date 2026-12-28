module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Driven
public import Planar.Linearised.Torus.ReconstructionCorrection
public import Planar.Linearised.Torus.TransportDerivativeBilinear
public import Planar.Linearised.Torus.Particles
public import FlowAnalysis.RealSolenoidalRetraction
public import ControlFoundations.PhysicalMatching

/-! # Classical physical paths along driven Euler arcs

Time differentiability in every Sobolev order and the driven equation
give all higher time derivatives by the bilinear transport estimate.
The reconstructed physical field agrees everywhere with the prescribed
one, including both time endpoints.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Return
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth realize ambient smooth periodic)
open RealSolenoidalRetraction (realPart realPart_isReal realPart_eq_self)
open TorusSobolev (Sobolev projection)
open PhysicalObservations (representativeField lift_representativeField toL2_representativeField)
open Planar.TorusCriterion (Driven)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 900000

variable {F : SmoothField} {S : ℝ} {Y : ℝ → SmoothField}

private def realRestriction (m : ℕ) : Sobolev m →L[ℝ] Space m :=
  (realPart m).codRestrict (RealSmoothSobolev.space m)
    (fun v => RealSobolevDensity.mem_space_of_isReal m _ (realPart_isReal m v))

private theorem realRestriction_realize (m : ℕ) (v : SmoothField) :
    realRestriction m (realize m v) = ofSmooth m v :=
  Subtype.ext (realPart_eq_self m (realize m v) (RealSobolevReality.realize_isReal m v))

private def project (m : ℕ) : Space m →L[ℝ] Space m :=
  (realRestriction m).comp (((projection (m : ℝ)).restrictScalars ℝ).comp (ambient m))

private theorem derivative (hy : Driven F S Y) (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivAt (fun r => ofSmooth m (Y r))
      (ofSmooth m F - project m (ofSmooth m (Convection.action (Y t) (Y t)))) t := by
  have h := (realRestriction m).hasFDerivAt.comp_hasDerivAt t (hy.deriv m t ht)
  rw [map_sub,realRestriction_realize] at h
  simp only [Function.comp_def,realRestriction_realize] at h
  exact h

/-- Constant forcing and smooth spatial data give a smooth curve at
every integer Sobolev order. The induction uses two more spatial orders
for the advecting field and one for the advected field. -/
theorem curve (hy : Driven F S Y) : SmoothCurve S Y := by
  intro m
  by_cases hS : 0 < S
  · apply contDiffOn_infty.mpr
    intro n
    induction n generalizing m with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun t ht => (derivative hy m t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      obtain ⟨B,hB⟩ := Convection.left m
      rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hS)]
      refine ⟨fun t ht => (derivative hy m t ht).differentiableAt.differentiableWithinAt,
        by simp,?_⟩
      have h := (B.contDiff.comp_contDiffOn (ih (m+2))).clm_apply (ih (m+1))
      apply ((contDiffOn_const (c := ofSmooth m F)).sub
        ((project m).contDiff.comp_contDiffOn h)).congr
      intro t ht
      rw [(derivative hy m t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hS t ht)]
      simp only [Function.comp_apply,hB]
  · apply (contDiffOn_const (c := ofSmooth m (Y 0))).congr
    intro t ht
    rw [show t = 0 from le_antisymm (ht.2.trans (le_of_not_gt hS)) ht.1]

theorem physical_representative (m : ℕ) (v : SmoothField) :
    physical m (ofSmooth m (period • v)) = toL2 (representativeField v) := by
  rw [toL2_representativeField, PhysicalObservations.physical]
  apply (PeriodL2.pullback period_pos).injective
  rw [physical_pullback,PeriodL2.pullback_smooth period_pos _ m]
  change (realize m (period • v)).val =
    (realize m (PeriodGeometry.pullback period_pos (PeriodGeometry.rescale period_pos v))).val
  rw [PeriodGeometry.pullback_rescale]

/-- Reconstruct the smooth path with the physical period and amplitude. -/
theorem path_of_curve (h : SmoothCurve S Y) :
    SmoothPath S (fun t => representativeField (Y t)) := by
  let w := fun t => toL2 (representativeField (Y t))
  have hw (m : ℕ) : ∃ v : ℝ → Space m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, physical m (v t) = w t := by
    refine ⟨fun t => ofSmooth m (period • Y t),?_,fun t _ => physical_representative m (Y t)⟩
    simp only [map_smul]
    exact (contDiffOn_const (c := period)).smul (h m)
  obtain ⟨k,hk,he⟩ := reconstruct_vector w hw
  apply hk.congr
  intro p hp
  have hi (i : Fin 2) : ∀ᵐ q ∂haar,
      component (representativeField (Y p.1) q) i = component (k p.1 q) i := by
    filter_upwards [he p.1 hp.1 i,Momentum.toL2_component_ae (representativeField (Y p.1)) i]
      with q hq hu
    exact (congrArg Complex.re hu).symm.trans hq
  have hh : ⇑(representativeField (Y p.1)) = ⇑(k p.1) := by
    apply eq_of_haar (representativeField (Y p.1)).continuous (k p.1).continuous
    filter_upwards [hi 0,hi 1] with q h₀ h₁
    exact Prod.ext h₀ h₁
  exact congrFun hh (toTorus p.2)

theorem path (hy : Driven F S Y) :
    SmoothPath S (fun t => representativeField (Y t)) :=
  path_of_curve (curve hy)

theorem solenoidal (hy : Driven F S Y) :
    Solenoidal S (fun t => representativeField (Y t)) := by
  intro t ht x
  rw [lift_representativeField]
  change PhysicalStress.divergence (PeriodGeometry.rescale period_pos (Y t)) x = 0
  rw [PeriodDifferential.divergence_rescale]
  exact hy.sol t ht _

end Planar.Linearised.Periodic.Return
