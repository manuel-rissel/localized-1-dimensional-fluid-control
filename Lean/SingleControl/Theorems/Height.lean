module
public import SingleControl.Theorems.Outlets
public import SingleControl.JointSeparation

/-! # Two inlet tests and the subspace on which both vanish -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Planar.ArcControl LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Inlet SingleControl.HeightTopology
open SingleControl.Reflection (LocalSaturation NoReflection FromRest)

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}

theorem height_controls (dom : Domain Ω Γ) (ht : Trace c φ) (h : HeightTest p φ) :
    LocalSaturation dom p φ ∧ Steering p φ := by
  have hl := (SignedRealization.height dom ht h).1
  exact ⟨hl,steering_of_local hl ht h.overlap⟩

/-- Every prescribed regular strip supplies an infinite-dimensional family
even after imposing the moment condition and finitely many additional
linear constraints. Every nonzero member has the obstruction of the flux alone. -/
theorem joint_failure (dom : Domain Ω Γ) {a b : ℝ} (h : Strip p a b) {n : ℕ}
    (L : Signal c →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ W : Submodule ℝ (Signal c), ¬ Module.Finite ℝ W ∧
      ∀ φ ∈ W, L φ = 0 ∧ moment p φ = 0 ∧ ¬ HeightTest p φ ∧
        φ ∈ LinearMap.range h.lift ∧
        (φ ≠ 0 → Overlap p φ ∧ (NoReflection p 0 ↔ LocalSaturation dom p φ) ∧
          (NoReflection p 0 ↔ Steering p φ) ∧ (NoReflection p 0 ↔ FromRest dom p φ)) := by
  obtain ⟨W,hi,hw⟩ := h.constraints L
  refine ⟨W,hi,fun φ hφ => ?_⟩
  obtain ⟨hl,hm,hh,ho,q,rfl⟩ := hw φ hφ
  refine ⟨hl,hm,hh,⟨q,rfl⟩,fun hn => ?_⟩
  obtain ⟨hs,hc,hr⟩ := h.obstruction dom q (fun he => hn (he ▸ map_zero _))
  exact ⟨ho hn,hs,hc.trans (steering_iff dom (signal_trace _) (ho hn)).symm,hr⟩

end SingleControl.Theorems
