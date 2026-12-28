module
public import SingleControl.PhaseTorusObservable

/-! # The terminal class of a curve with homogeneous contact -/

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


theorem carried (hy : Driven F S Y) (hS : 0 < S)
    (hp : Preserves Y S A) (hc : Contact Y Z S A)
    (ha : IsClosed (A : Set (Sobolev (m:ℝ)))) (hz : ∀ t ∈ Icc (0:ℝ) S, Z t ∈ solenoidalFields)
    (hs : s ∈ Icc (0:ℝ) S) (hu : Linearized Y s S U) (hi : U s = Z s) :
    realize m (Z S) - realize m (U S) ∈ A := by
  have hex (t : ℝ) : ∃ W, t ∈ Icc (0:ℝ) S → Linearized Y 0 S W ∧ W t = Z t := by
    by_cases ht : t ∈ Icc (0:ℝ) S
    · obtain ⟨W,hw⟩ := through hy ht (hz t ht)
      exact ⟨W,fun _ => hw⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose W hw using hex
  apply (Separation.mem_iff_all_annihilators_vanish A ha _).mpr
  intro φ hφ
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) := observable hy hp hc hw φ hφ ht
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :=
    constant_of_derivWithin_zero (fun x hx => (hder x hx).differentiableWithinAt)
      (fun x hx => (hder x (Ico_subset_Icc_self hx)).derivWithin
        (uniqueDiffOn_Icc hS _ (Ico_subset_Icc_self hx))) t ht
  have he := (h S (right_mem_Icc.mpr hS.le)).trans (h s hs).symm
  have he' := linear_unique hy hs (subinterval (hw s hs).1 hs.1 le_rfl) hu
    ((hw s hs).2.trans hi.symm)
  rw [(hw S (right_mem_Icc.mpr hS.le)).2,he'] at he
  rw [map_sub,he,sub_self]

theorem endpoint (hy : Driven F S Y) (hS : 0 < S)
    (hp : Preserves Y S A) (hc : Contact Y Z S A)
    (ha : IsClosed (A : Set (Sobolev (m:ℝ)))) (hz : ∀ t ∈ Icc (0:ℝ) S, Z t ∈ solenoidalFields)
    (hmean : physicalMean (Z 0) = 0) (h₀ : realize m (Z 0) ∈ A) :
    realize m (Z S) ∈ A := by
  have ht := left_mem_Icc.mpr hS.le
  obtain ⟨U,hu,hi⟩ := through hy ht (hz _ ht)
  have hd := carried hy hS hp hc ha hz ht hu hi
  have h := A.add_mem hd (hp 0 ht U hu (by rwa [hi]) (by rwa [hi]))
  rwa [sub_add_cancel] at h

end SingleControl.Phases.Periodic
