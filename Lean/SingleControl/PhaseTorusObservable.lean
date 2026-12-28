module
public import SingleControl.PhaseTorusThrough

/-! # Terminal observables and first-order comparison modulo the closed space -/

@[expose] public noncomputable section
namespace SingleControl.Phases.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.RotationEquations (mixed mixed_add mixed_sub)
open ControlFoundations.ScalarForcing (mixed_scale)
open ControlFoundations.AdjointMean (average)
open Planar.TorusCriterion (subinterval backward_linear slope_zero B_deriv tangent)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {F : Family}
  {Y Z W U D : ℝ → SmoothField} {v : SmoothField} {s S t a b : ℝ}
  {k : Energy.Forcing}

def Preserves (Y : ℝ → SmoothField) (S : ℝ) (A : Submodule ℝ (Sobolev (m:ℝ))) : Prop :=
  ∀ t ∈ Icc (0:ℝ) S, ∀ W : ℝ → SmoothField, Linearized Y t S W →
    physicalMean (W t) = 0 → realize m (W t) ∈ A → realize m (W S) ∈ A

theorem preserves (hS : 0 < S) (hy : Path k S Y D) (ha : Stable m k A)
    (h₀ : realize m (Y 0) ∈ A) (he : realize m (Y S) ∈ A)
    (hf : ∀ t ∈ Icc (0:ℝ) S, realize m (D t) ∈ A) : Preserves Y S A := by
  intro t ht W hw hw₀ h
  exact ha S hS Y D hy h₀ he hf t ht _ _
    (subset_closure ⟨W,hw,hw₀,(mean_transport (driven hy) ht hw).trans hw₀,rfl⟩) h

/-- At time t choose a differentiable representative of Z modulo A that
agrees with Z at t and has precisely the homogeneous derivative there. -/
def Contact (Y Z : ℝ → SmoothField) (S : ℝ) (A : Submodule ℝ (Sobolev (m:ℝ))) : Prop :=
  ∀ t ∈ Icc (0:ℝ) S, ∃ R : ℝ → SmoothField, R t = Z t ∧
    HasDerivAt (fun x => realize m (R x)) (-mixed m (Y t) (Z t)) t ∧
    ∀ x ∈ Icc (0:ℝ) S, Z x - R x ∈ solenoidalFields ∧
      physicalMean (Z x - R x) = 0 ∧ realize m (Z x - R x) ∈ A

theorem observable (hy : Driven F S Y) (hp : Preserves Y S A) (hc : Contact Y Z S A)
    {W : ℝ → ℝ → SmoothField}
    (hw : ∀ t ∈ Icc (0:ℝ) S, Linearized Y 0 S (W t) ∧ W t t = Z t)
    (φ : Sobolev (m:ℝ) →L[ℝ] ℝ) (hφ : ∀ y ∈ A, φ y = 0)
    (ht : t ∈ Icc (0:ℝ) S) :
    HasDerivWithinAt (fun x => φ (realize m (W x S))) 0 (Icc 0 S) t := by
  obtain ⟨M,_,hM⟩ := uniform_bound m hy (ht.1.trans ht.2)
  obtain ⟨R,he,hd,hr⟩ := hc _ ht
  obtain ⟨hW,hW'⟩ := hw _ ht
  have hh := hd.sub (hW.deriv m t ht)
  rw [hW'] at hh
  change HasDerivAt (fun x => realize m (R x) - realize m (W t x))
    (-mixed m (Y t) (Z t) - -mixed m (Y t) (Z t)) t at hh
  rw [sub_self] at hh
  apply slope_zero (C := ‖φ‖*M) hh
  intro x hx
  obtain ⟨hsol,hz,ha⟩ := hr _ hx
  obtain ⟨K,hK,hK'⟩ := between hy hx hsol
  obtain ⟨hU,hU'⟩ := hw _ hx
  have h₀ := hφ _ (hp x hx K hK (by rwa [hK']) (by rwa [hK']))
  have h := hM x hx _ _ ((subinterval hU hx.1 le_rfl).sub hK) (subinterval hW hx.1 le_rfl)
  rw [dist_eq_norm,dist_eq_norm,hK',hU',sub_sub_cancel] at h
  rw [hW',he,sub_self,dist_zero_right,dist_eq_norm,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (norm_nonneg φ))
  refine le_trans ?_ (φ.le_opNorm _)
  rw [map_sub,map_sub,map_sub,h₀,sub_zero]

end SingleControl.Phases.Periodic
