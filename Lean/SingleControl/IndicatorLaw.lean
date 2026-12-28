module
public import SingleControl.InteriorFormula
public import SingleControl.PeriodicExtraFormula

/-! # The localized forcing in the momentum equation

Multiplication by the indicator of the control region keeps the three-vortex
profile unchanged, including for rotated or reflected periodic charts.
The identities also hold for the actual L² forcing in the evolution theorems.
-/

@[expose] public noncomputable section
namespace SingleControl

open Set MeasureTheory

namespace Interior
open LocalizedBoundary LocalizedBoundary.Spatial

variable {ω : Set Plane} {a : ℝ} {z : Plane}

theorem formula_indicator (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω) (c : ℝ) :
    ω.indicator (c • formula a z) = c • formula a z := by
  rw [formula_eq ha]
  exact indicator_eq_self.mpr ((Function.support_const_smul_subset c _).trans
    ((subset_tsupport _).trans (Planar.Profile.localized ha (z := z) (fun _ h => hω h.le))))

theorem field_indicator_ae (Ω : Set Plane) (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω)
    (c : ℝ) :
    ⇑(c • field Ω ha z) =ᵐ[volume.restrict Ω] ω.indicator (c • formula a z) := by
  rw [formula_indicator ha hω]
  have h : ⇑(field Ω ha z) =ᵐ[volume.restrict Ω] formula a z := by
    unfold field ofTest
    exact MemLp.coeFn_toLp _
  exact (Lp.coeFn_smul c _).trans (h.const_smul c)

end Interior

namespace PeriodicExtra
open ControlFoundations ControlFoundations.Registry
variable {ω : Set Torus} {e : ℂ ≃ₗᵢ[ℝ] ℂ} {z : Plane} {a : ℝ} {W : C(Torus, Plane)}

theorem Formula.indicator (h : Formula e W z a) (hω : Periodic.Disk z (3*a) ⊆ ω) (c : ℝ) :
    ω.indicator (c • ⇑W) = c • ⇑W := by
  apply indicator_eq_self.mpr
  apply (Function.support_const_smul_subset c _).trans
  intro q hq
  apply hω
  by_contra he
  exact hq (h.2 q he)

theorem Formula.toL2_indicator_ae (h : Formula e W z a)
    (hω : Periodic.Disk z (3*a) ⊆ ω) (c : ℝ) (i : Fin 2) :
    (fun q => (c • toL2 W) i q) =ᵐ[haar]
      fun q => (component (ω.indicator (c • ⇑W) q) i : ℂ) := by
  rw [h.indicator hω, ← SmoothObservables.toL2_smul]
  exact Momentum.toL2_component_ae (c • W) i

end PeriodicExtra
end SingleControl
