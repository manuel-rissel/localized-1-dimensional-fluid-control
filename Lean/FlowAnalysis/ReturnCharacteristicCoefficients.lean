module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ReturnCharacteristicFields

@[expose] public section

/-!
# The fixed smooth periodic coefficients in the actual characteristic formula

All four operator-valued weights are constructed from the proved return
flow, its actual fundamental family, and its positive visiting denominator.
Their periodicity and joint smoothness are proved.  The raw path and forcing
are identified with the literal endpoint-field formula of the return Sobolev
module, so that its endpoint-independent estimates apply without a remaining
coefficient-identification premise.
-/

noncomputable section

namespace FlowAnalysis.ReturnCharacteristicCoefficients

open Periodization LocalTorusForcing TorusFourier
open ReturnCharacteristicData ReturnCharacteristicFields CharacteristicBounds

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

theorem trajectoryCutoff_periodic (d : Data ω) (x : Plane) (k : Lattice) :
    CharacteristicControl.trajectoryCutoff (flow d) (cutoff d) (x + shift 1 k) =
      CharacteristicControl.trajectoryCutoff (flow d) (cutoff d) x :=
  CharacteristicGeometry.trajectoryCutoff_add (flow d) (cutoff d) (shift 1 k)
    (fun t y => flow_shift d t y k) (fun t y => cutoff_periodic d t y k) x

theorem pathWeight_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    pathWeight (flow d) (cutoff d) 1 (t, x + shift 1 k) =
      pathWeight (flow d) (cutoff d) 1 (t, x) := by
  simp only [pathWeight, initialFoot, inverse_shift, trajectoryCutoff_periodic]

theorem controlWeight_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    controlWeight (flow d) (cutoff d) 1 (t, x + shift 1 k) =
      controlWeight (flow d) (cutoff d) 1 (t, x) := by
  simp only [controlWeight, initialFoot, inverse_shift, cutoff_periodic, trajectoryCutoff_periodic]

theorem all_coefficients_contDiff (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (pathLeftCoefficient (flow d) (fundamental d) (cutoff d) 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) (pathRightCoefficient (flow d) (fundamental d) (cutoff d) 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) (controlLeftCoefficient (flow d) (fundamental d) (cutoff d) 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) (controlRightCoefficient (flow d) (fundamental d) (cutoff d) 1) :=
  coefficients_contDiff (flow d) (fundamental d) (cutoff d) 1
    (flow_contDiff d) (inverse_contDiff d) (fundamental_contDiff d) (cutoff_contDiff d)
    (denominator_ne_zero d)

def pathLeft (d : Data ω) : ProjectedReturnSobolev.Coefficient where
  value := pathLeftCoefficient (flow d) (fundamental d) (cutoff d) 1
  smooth := (all_coefficients_contDiff d).1
  periodic := fun t x k => by
    simp only [pathLeftCoefficient, pathWeight_periodic, initialFoot, inverse_shift,
      fundamental_periodic]

def pathRight (d : Data ω) : ProjectedReturnSobolev.Coefficient where
  value := pathRightCoefficient (flow d) (fundamental d) (cutoff d) 1
  smooth := (all_coefficients_contDiff d).2.1
  periodic := fun t x k => by
    simp only [pathRightCoefficient, pathWeight_periodic, initialFoot, inverse_shift,
      fundamental_periodic]

def controlLeft (d : Data ω) : ProjectedReturnSobolev.Coefficient where
  value := controlLeftCoefficient (flow d) (fundamental d) (cutoff d) 1
  smooth := (all_coefficients_contDiff d).2.2.1
  periodic := fun t x k => by
    simp only [controlLeftCoefficient, controlWeight_periodic, initialFoot, inverse_shift,
      fundamental_periodic]

def controlRight (d : Data ω) : ProjectedReturnSobolev.Coefficient where
  value := controlRightCoefficient (flow d) (fundamental d) (cutoff d) 1
  smooth := (all_coefficients_contDiff d).2.2.2
  periodic := fun t x k => by
    simp only [controlRightCoefficient, controlWeight_periodic, initialFoot, inverse_shift,
      fundamental_periodic]

theorem finalFoot_eq_initialFoot (d : Data ω) (p : ℝ × Plane) :
    finalFoot (flow d) 1 p = initialFoot (flow d) p := by
  simp only [finalFoot, flow_final, Equiv.refl_apply]

theorem rawPath_eq_endpointField (d : Data ω) (v₀ v₁ : Plane → Plane) (t : ℝ) (x : Plane) :
    rawPath d v₀ v₁ t x = ProjectedReturnSobolev.endpointField d.word
      (pathLeft d) (pathRight d) v₀ v₁ t x := by
  change CharacteristicControl.eulerianRawPath (flow d) (fundamental d) (cutoff d)
    1 v₀ v₁ t x = _
  rw [eulerianRawPath_decomposition (flow d) (fundamental d) (cutoff d) 1 v₀ v₁ (t, x),
    finalFoot_eq_initialFoot]
  rfl

theorem rawControl_eq_endpointField (d : Data ω) (v₀ v₁ : Plane → Plane) (t : ℝ) (x : Plane) :
    rawControl d v₀ v₁ t x = ProjectedReturnSobolev.endpointField d.word
      (controlLeft d) (controlRight d) v₀ v₁ t x := by
  change CharacteristicControl.eulerianRawControl (flow d) (fundamental d) (cutoff d)
    1 v₀ v₁ t x = _
  rw [eulerianRawControl_decomposition (flow d) (fundamental d) (cutoff d) 1 v₀ v₁ (t, x),
    finalFoot_eq_initialFoot]
  rfl

theorem rawPath_add_endpoints (d : Data ω) (v₀ v₁ w₀ w₁ : Plane → Plane) (t : ℝ) (x : Plane) :
    rawPath d (v₀ + w₀) (v₁ + w₁) t x = rawPath d v₀ v₁ t x + rawPath d w₀ w₁ t x := by
  simp only [rawPath_eq_endpointField, ProjectedReturnSobolev.endpointField, Pi.add_apply,
    map_add]
  abel

theorem rawPath_smul_endpoints (d : Data ω) (c : ℝ) (v₀ v₁ : Plane → Plane) (t : ℝ) (x : Plane) :
    rawPath d (c • v₀) (c • v₁) t x = c • rawPath d v₀ v₁ t x := by
  simp only [rawPath_eq_endpointField, ProjectedReturnSobolev.endpointField, Pi.smul_apply,
    map_smul, smul_add]

theorem rawControl_add_endpoints (d : Data ω) (v₀ v₁ w₀ w₁ : Plane → Plane) (t : ℝ) (x : Plane) :
    rawControl d (v₀ + w₀) (v₁ + w₁) t x =
      rawControl d v₀ v₁ t x + rawControl d w₀ w₁ t x := by
  simp only [rawControl_eq_endpointField, ProjectedReturnSobolev.endpointField, Pi.add_apply,
    map_add]
  abel

theorem rawControl_smul_endpoints (d : Data ω) (c : ℝ) (v₀ v₁ : Plane → Plane)
    (t : ℝ) (x : Plane) :
    rawControl d (c • v₀) (c • v₁) t x = c • rawControl d v₀ v₁ t x := by
  simp only [rawControl_eq_endpointField, ProjectedReturnSobolev.endpointField, Pi.smul_apply,
    map_smul, smul_add]

/-- Linearity is in the pair of endpoint fields for the fixed constructed schedule. -/
def rawPathLinear (d : Data ω) :
    ((Plane → Plane) × (Plane → Plane)) →ₗ[ℝ] (ℝ → Plane → Plane) where
  toFun v := rawPath d v.1 v.2
  map_add' v w := funext fun t => funext fun x =>
    rawPath_add_endpoints d v.1 v.2 w.1 w.2 t x
  map_smul' c v := funext fun t => funext fun x => rawPath_smul_endpoints d c v.1 v.2 t x

def rawControlLinear (d : Data ω) :
    ((Plane → Plane) × (Plane → Plane)) →ₗ[ℝ] (ℝ → Plane → Plane) where
  toFun v := rawControl d v.1 v.2
  map_add' v w := funext fun t => funext fun x =>
    rawControl_add_endpoints d v.1 v.2 w.1 w.2 t x
  map_smul' c v := funext fun t => funext fun x => rawControl_smul_endpoints d c v.1 v.2 t x

end FlowAnalysis.ReturnCharacteristicCoefficients
