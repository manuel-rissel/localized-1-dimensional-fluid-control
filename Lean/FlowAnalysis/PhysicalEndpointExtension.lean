module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSolenoidalRetraction
public import FlowAnalysis.SmoothFreeEvolution

@[expose] public section

/-!
# Endpoint maps need only be supplied on the genuine physical phase space

A nonnegative-time free endpoint map on actual real weakly solenoidal
Sobolev fields is extended to the complex ambient Sobolev space by the
proved physical retraction. Negative time is clamped to zero. Compatibility
and precisely the continuity hypotheses used by the control construction
follow from their usual physical-space counterparts.

This is a proved extension operation. No solution map or well-posedness
interface is asserted to exist, and no complex Navier--Stokes evolution or
backward viscous solution is required.
-/

noncomputable section

namespace FlowAnalysis.PhysicalEndpointExtension

open Set MeasureTheory TorusFourier TorusSobolev TorusReal RealSmoothSobolev
open TorusWeakDivergence RealSobolevReality RealSolenoidalRetraction
open WeakSolenoidalCharacterization
open scoped NNReal

abbrev Plane := ℝ × ℝ

/-- The usual physical phase condition refers to actual measurable fields
and to actual weak integral pairings. -/
abbrev Phase (s : ℝ) := {u : Sobolev s // IsReal u.val ∧ IsWeaklySolenoidal u.val}

def project (s : ℝ) (u : Sobolev s) : Phase s :=
  ⟨retraction s u, retraction_isReal s u, retraction_isWeaklySolenoidal s u⟩

@[simp] theorem project_coe (s : ℝ) (u : Sobolev s) :
    (project s u).val = retraction s u := rfl

theorem project_continuous (s : ℝ) : Continuous (project s) :=
  (retraction s).continuous.subtype_mk _

@[simp] theorem project_phase (s : ℝ) (u : Phase s) : project s u.val = u := by
  apply Subtype.ext
  exact retraction_eq_self s u.val u.property.1 u.property.2

def ofSmooth (m : ℕ) (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) : Phase (m : ℝ) :=
  ⟨realize m v, realize_isReal m v,
    (sobolev_projection_eq_self_iff _ _).mp (PhysicalPhaseSpace.projection_realize m v hv)⟩

@[simp] theorem ofSmooth_coe (m : ℕ) (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) :
    (ofSmooth m v hv).val = realize m v := rfl

theorem project_realize (m : ℕ) (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) :
    project (m : ℝ) (realize m v) = ofSmooth m v hv := by
  apply Subtype.ext
  exact retraction_realize m v hv

/-- All standard endpoint data are evaluated at nonnegative time and on
real weakly solenoidal fields. -/
def extend (s : ℝ) (Ψ : ℝ≥0 → Phase s → Phase s)
    (t : ℝ) (u : Sobolev s) : Sobolev s :=
  (Ψ (Real.toNNReal t) (project s u)).val

theorem extend_on_phase (s : ℝ) (Ψ : ℝ≥0 → Phase s → Phase s)
    (t : ℝ≥0) (u : Phase s) : extend s Ψ t u.val = (Ψ t u).val := by
  simp only [extend, Real.toNNReal_coe, project_phase]

theorem extend_continuous (s : ℝ) (Ψ : ℝ≥0 → Phase s → Phase s)
    (hΨ : ∀ t, Continuous (Ψ t)) (t : ℝ) : Continuous (extend s Ψ t) :=
  continuous_subtype_val.comp ((hΨ _).comp (project_continuous s))

theorem extend_continuousAt_zero (s : ℝ) (Ψ : ℝ≥0 → Phase s → Phase s)
    (u : Sobolev s)
    (hΨ : ContinuousAt (fun p : ℝ≥0 × Phase s => Ψ p.1 p.2) (0, project s u)) :
    ContinuousAt (fun p : ℝ × Sobolev s => extend s Ψ p.1 p.2) (0, u) := by
  have hc : Continuous (fun p : ℝ × Sobolev s => (Real.toNNReal p.1, project s p.2)) :=
    (continuous_real_toNNReal.comp continuous_fst).prodMk
      ((project_continuous s).comp continuous_snd)
  have he : ContinuousAt (fun p : ℝ≥0 × Phase s => (Ψ p.1 p.2).val)
      (Real.toNNReal (0 : ℝ), project s u) := by
    simpa only [Real.toNNReal_zero, Function.comp_def] using
      continuous_subtype_val.continuousAt.comp hΨ
  exact he.comp (f := fun p : ℝ × Sobolev s =>
    (Real.toNNReal p.1, project s p.2)) (x := (0, u)) hc.continuousAt

/-- Compatibility refers to the same physical free solution curves already
present in the standard data. -/
def Compatible {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (Ψ : ℝ≥0 → Phase (m : ℝ) → Phase (m : ℝ)) : Prop :=
  ∀ t : ℝ≥0, ∀ v : SmoothField,
    ∀ hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0,
      (Ψ t (ofSmooth m v hv)).val = realize m (D.curve v t)

theorem extend_compatible {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (Ψ : ℝ≥0 → Phase (m : ℝ) → Phase (m : ℝ)) (hΨ : Compatible D m Ψ) :
    SmoothFreeEvolution.EndpointCompatible D m (extend (m : ℝ) Ψ) := by
  intro t ht v hv
  change (Ψ (Real.toNNReal t) (project (m : ℝ) (realize m v))).val = _
  rw [project_realize m v hv, hΨ, Real.coe_toNNReal t ht]

/-- The exact three ambient hypotheses in the control theorems are derived
from standard physical-space compatibility and continuity. -/
theorem extension_conditions {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (Ψ : ℝ≥0 → Phase (m : ℝ) → Phase (m : ℝ))
    (hcompatible : Compatible D m Ψ)
    (hcontinuous : ∀ t, Continuous (Ψ t))
    (hjoint : ∀ (v : SmoothField)
      (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0),
      ContinuousAt (fun p : ℝ≥0 × Phase (m : ℝ) => Ψ p.1 p.2) (0, ofSmooth m v hv)) :
    SmoothFreeEvolution.EndpointCompatible D m (extend (m : ℝ) Ψ) ∧
      (∀ t : ℝ, 0 ≤ t → Continuous (extend (m : ℝ) Ψ t)) ∧
      (∀ x ∈ PhysicalPhaseSpace.smoothStates m,
        ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => extend (m : ℝ) Ψ p.1 p.2) (0, x)) := by
  refine ⟨extend_compatible D m Ψ hcompatible,
    fun t _ => extend_continuous (m : ℝ) Ψ hcontinuous t, ?_⟩
  rintro x ⟨v, hv, rfl⟩
  apply extend_continuousAt_zero
  rw [project_realize m v hv]
  exact hjoint v hv

end FlowAnalysis.PhysicalEndpointExtension
