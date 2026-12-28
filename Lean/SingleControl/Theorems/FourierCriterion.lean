module
public import SingleControl.Theorems.FourierObservation

/-! # Corollary 6.4 with nonlinear terminal observations

The two real phases of each frequency can be controlled independently.
Necessity uses the observation with derivative given by the omitted
mode and the closed restrictions on the reachable set from rest.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar Planar.Fourier Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder

open Planar.TorusCriterion (spanFamily)
open PhysicalTranslation (operator_realize)

variable {Z : Set Freq} {k l : Freq}

theorem cosine_ne (hk : k ≠ 0) : phases.cosine k ≠ 0 := by
  intro h
  have he : (cosine k (tangent k)).val 0 = 0 :=
    congrArg (fun u : SmoothField => u.val 0) h
  rw [cosine_apply,map_zero,Real.cos_zero,one_smul] at he
  exact tangent_ne hk he

theorem phase_span (Z : Set Freq) :
    spanFamily (seed Z) = Modes.hull phases Z := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (mode_mem i.1.property _)
  · exact seed_span Z _ (fun i => Submodule.subset_span ⟨i,rfl⟩)

/-- Independent coefficients give nonlinear control whenever the
constant-force order-one space is locally saturating. -/
theorem nonlinear_of_local [Fintype Z] (h : LocallySaturating (Modes.hull phases Z)) :
    FamilyControls (profiles Z) := by
  rw [profiles_eq]
  apply family_controls_of_saturation (seed_sol Z) (seed_mean Z)
  rwa [phase_span]

/-- A translation fixing the forcing fixes all endpoints from rest.
An omitted cosine has nonzero differential as its own observation. -/
theorem full_subgroup [Fintype Z] (h : FamilyControls (profiles Z)) :
    AddSubgroup.closure Z = ⊤ := by
  by_contra hn
  obtain ⟨p,hp,k,hk,hm⟩ := proper_period hn
  rw [profiles_eq] at h
  have hc := h.terminal_closure (v := phases.cosine k)
    (cosine_divergence k) (zero_mean k).1 (cosine_ne hk)
  have hi := period_obstruction hp hc
  rw [operator_realize] at hi
  exact shift_moves hk hm (RealSmoothSobolev.realize_injective 0 hi)

/-- On a single circle the nonlinear convection vanishes on the
forcing space. An off-circle mode therefore cannot be approximated. -/
theorem different_lengths [Fintype Z] (h : FamilyControls (profiles Z)) :
    ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l := by
  by_contra hn
  obtain ⟨r,hr⟩ := common_circle hn
  obtain ⟨k,hk,hd⟩ := off_circle r
  obtain ⟨b,hb⟩ := off_circle_excluded hr hk hd
  have hm : mode k b ≠ 0 := fun he => hb (he.symm ▸ (Modes.hull phases Z).zero_mem)
  rw [profiles_eq] at h
  have ht := h.terminal_closure (sol k b) (mean_zero k b) hm
  obtain ⟨v,hv,he⟩ := shell_obstruction hr ht
  exact hb (RealSmoothSobolev.realize_injective 0 he ▸ hv)

/-- Corollary 6.4. Sign symmetry can be omitted because the two real
phases at a negative frequency are already in the same real span. -/
theorem corollary_6_4 [Fintype Z] (hz : ∀ k ∈ Z, k ≠ 0) :
    (Lattice Z ↔ LocallySaturating (Modes.hull phases Z)) ∧
    (LocallySaturating (Modes.hull phases Z) ↔ FamilyControls (profiles Z)) := by
  have ha := (fourier_control_criterion hz).1
  exact ⟨ha,nonlinear_of_local,fun h => ha.mp ⟨full_subgroup h,different_lengths h⟩⟩

/-- The symmetric finite set, the explicit arithmetic tests, and S₁ᶜ
in the notation of the four return spaces. -/
theorem corollary_6_4_symmetric (Z : Set Freq) (hf : Z.Finite)
    (hz : ∀ k ∈ Z, k ≠ 0) (_hs : ∀ k ∈ Z, -k ∈ Z) :
    let _ := hf.fintype
    let E := Energy.Torus.space 1 .constant (Modes.hull phases Z)
    ((AddSubgroup.closure Z = ⊤ ∧ ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l) ↔
      Energy.Torus.Local 1 E) ∧ (Energy.Torus.Local 1 E ↔ FamilyControls (profiles Z)) := by
  let _ := hf.fintype
  dsimp only
  rw [Energy.Torus.constant_one]
  exact corollary_6_4 hz

/-- The pair cited in the paper works with independent coefficients. -/
theorem example_independent :
    let Z := signedPair (1,0) (1,1)
    letI := (show Z.Finite by simp [Z,signedPair]).fintype
    FamilyControls (profiles Z) ∧ Module.finrank ℝ (Modes.hull phases Z) = 4 := by
  intro Z
  let _ := (show Z.Finite by simp [Z,signedPair]).fintype
  exact ⟨nonlinear_of_local optimal_example.1,optimal_example.2⟩

end SingleControl.Theorems
