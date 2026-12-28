module
public import SingleControl.ResetEvolutionSchedule
public import SingleControl.AverageMotion

/-! # Reset by a finite sequence of spatial motions -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


local notation "μ" => volume.restrict Ω
variable {A : Set (Plane → Plane)} {D : Set (Data Ω b)} {ε : ℝ}

def motion (dom : Domain Ω Γ) {f : Plane → Plane} (hf : MeasurePreserving f μ μ) : Update Ω :=
  ⟨fun q => recover dom (Grid.rearrange hf q),
    (recover dom).continuous.comp (Grid.rearrange hf).continuous⟩

def motions (dom : Domain Ω Γ) (A : Set (Plane → Plane)) : Set (Update Ω) :=
  {J | ∃ f ∈ A, ∃ hf : MeasurePreserving f μ μ, J = motion dom hf}

theorem motion_approximates (dom : Domain Ω Γ) (hi : id ∈ A)
    (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (ht : ∀ η > 0, Nonempty (Grid.Tiling μ A η)) :
    Approximates dom (motions dom A) := by
  intro C hC η hη
  obtain ⟨f,hf,hp,h⟩ := Grid.reset_motion dom hi hm ht hC hη
  refine ⟨_,⟨f,hf,hp,rfl⟩,fun q hq => ?_⟩
  have he := h q hq
  rw [map_sub,map_sub] at he
  exact he

/-- Given the spatial tilings and their allowed moves, a common finite
sequence of rearrangements and free evolution removes the vorticity
uniformly on compact families. No wall signal is asserted here. -/
theorem motion_reset (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (ht : ∀ η > 0, Nonempty (Grid.Tiling μ A η)) (hc : IsCompact D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ Z : C(Data Ω b, Scalar Ω),
      Schedule dom ν a ((b-a)/n) (motions dom A) n Z ∧ ∀ p ∈ D, ‖Z p‖ < ε :=
  scheduled_reset dom hν ha hab (motion_approximates dom hi hm ht) hc hε

/-- Compact approximation of each individual motion in the velocity
norm suffices. The approximating maps may depend on the incident family. -/
theorem approximation_trans (dom : Domain Ω Γ) {U V : Set (Update Ω)}
    (hU : Approximates dom U)
    (h : ∀ J ∈ U, ∀ C : Set (Scalar Ω), IsCompact C → ∀ η > 0,
      ∃ L ∈ V, ∀ q ∈ C, ‖L q - J q‖ < η) : Approximates dom V := by
  intro C hC η hη
  obtain ⟨J,hJ,hJ'⟩ := hU C hC _ (half_pos hη)
  obtain ⟨L,hL,hL'⟩ := h J hJ C hC _ (half_pos hη)
  refine ⟨L,hL,fun q hq => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (J q) _).trans_lt
    ((add_lt_add (hL' q hq) (hJ' q hq)).trans_eq (add_halves η))

end SingleControl.Reset
