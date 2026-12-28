module
public import SingleControl.Theorems.IncrementSignals
public import SingleControl.UniformReturnRule

/-! # Physical compact families of uniform translations on a bounded domain -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Passage WallEvolution
open SingleControl.UniformReturn.Bounded
variable {Ω Γ : Set Plane} {l L R T ε : ℝ}
    {ι J : Type} [Fintype ι] [TopologicalSpace J] [CompactSpace J]
    {w : ι → X Ω} {B : Set (Solenoidal Ω)}

theorem bounded_solutions (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l)
    (L R T : ℝ) :
    Implements (clock dom w hl L R T) (fun a b u q x y =>
      End q.ν a b (Multiple.drive q.F w u) x y) := by
  refine ⟨fun hf => hf,?_⟩
  intro a b c u v q x y z hab hbc hu hv hx hy
  apply End.merge _ _ dom (hl.trans_le q.band.1) hab hbc
    (drive_mem q w (hu.merge hv) 0) (y := y)
  · apply hx.congr
    intro t ht
    have he (i) := hv.left (u := fun _ => u) 0 i ht.2
    simp only [Multiple.drive,he]
  · apply hy.congr
    intro t ht
    have he (i) := hu.right (v := fun _ => v) 0 i ht.1
    simp only [Multiple.drive,he]

/-- The support window and command family precede the choices of
initial velocity, viscosity and the full time-dependent external force. -/
theorem bounded (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l) (L R T : ℝ)
    (hB : IsCompact B) (Z : C(J,Solenoidal Ω))
    (hz : ∀ j, Z j ∈ translations dom w hl L R T) (he : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ a b, Window T a b → b-a < δ →
      ∃ u : J → ι → ℝ → ℝ, Controls a b u ∧ ∀ j, ∀ q : Parameters Ω l L R T,
        ∀ x ∈ B, ∃ y, End q.ν a b (Multiple.drive q.F w (u j)) x y ∧
          dist y (x + Z j) < ε' := by
  obtain ⟨δ,hδ,h⟩ := translation (clock dom w hl L R T) hB Z hz (half_pos he)
  refine ⟨_,half_pos he,half_lt_self he,δ,hδ,fun a b hab hd => ?_⟩
  obtain ⟨f,hf,ht⟩ := h a b hab hd
  obtain ⟨u,hu,hv⟩ := hf.signals (bounded_solutions dom w hl L R T)
  exact ⟨u,hu,fun j q x hx => ⟨_,hv j q x,ht j q x hx⟩⟩

/-- Membership in any one of the four generated spaces suffices. The
choice of space can even depend on the parameter. -/
theorem bounded_generated (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hl : 0 < l) (L R T : ℝ) (hB : IsCompact B) (Z : C(J,Solenoidal Ω))
    (hz : ∀ j, ∃ k : Energy.Forcing, Z j ∈ Energy.space dom (energy Ω) k (range w) ∨
      ∃ z ∈ Energy.space dom (Energy.identity Ω) k (range w), energy Ω z = Z j)
    (he : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ a b, Window T a b → b-a < δ →
      ∃ u : J → ι → ℝ → ℝ, Controls a b u ∧ ∀ j, ∀ q : Parameters Ω l L R T,
        ∀ x ∈ B, ∃ y, End q.ν a b (Multiple.drive q.F w (u j)) x y ∧
          dist y (x + Z j) < ε' := by
  apply bounded dom w hl L R T hB Z _ he
  intro j
  obtain ⟨k,h|⟨z,hz',heq⟩⟩ := hz j
  · exact translated_zero dom hw hl L R T k h
  · rw [← heq]
    exact translated_one dom hw hl L R T k hz'

end SingleControl.Theorems.Increments
