module
public import SingleControl.Theorems.TorqueSpace

/-! # Smooth realization of the two disk jumps -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample DiskControl
open SingleControl.Energy
open SingleControl.UniformReturn SingleControl.UniformReturn.Bounded
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {o : Plane} {R : ℝ}
variable {U V : Data Ω} {K l L T ν a b h m d M : ℝ}

open SingleControl.Theorems.Increments

variable {ι J : Type} [Fintype ι] [TopologicalSpace J] [CompactSpace J]
  {w : ι → X Ω} {ε : ℝ}

theorem Circular.realize (p : Circular dom o U V) (hw : FixedWall.Profiles w)
    (hs : Saturating dom (range w)) (hl : 0 < l) (L R : ℝ)
    (x y : C(J,Solenoidal Ω)) (N : C(J,ℝ)) (hn : ∀ j, 0 < N j)
    (hab : Window T a b) (he : 0 < ε) :
    ∃ u : J → ι → ℝ → ℝ, Controls a b u ∧
      ∀ j, ∀ q : Parameters Ω l L R T, ∃ z,
        End q.ν a b (Multiple.drive q.F w (u j)) (x j) z ∧
        dist z (idle dom hl a b q (x j + firstJump dom U V (N j) (b-a) (x j) (y j)) +
          lastJump dom U V (N j) (b-a) (x j) (y j)) < ε := by
  have hc := jump_continuity dom U V x y N hn (sub_pos.mpr hab.2.1)
  let X : C(J,Solenoidal Ω) := ⟨_,hc.1⟩
  let Y : C(J,Solenoidal Ω) := ⟨_,hc.2⟩
  have hk := kernel_available dom hw hs hl L R T
  have h₀ : ∀ j, X j ∈ translations dom w hl L R T :=
    fun j => hk (p.kernel (N j) (b-a) (x j) (y j)).1
  have h₁ : ∀ j, Y j ∈ translations dom w hl L R T :=
    fun j => hk (p.kernel (N j) (b-a) (x j) (y j)).2
  obtain ⟨u,hu,hv⟩ := bounded_schedule dom w hl (isCompact_range x.continuous)
    X h₀ ((Schedule.start hab).add Y h₁) he
  exact ⟨u,hu,fun j q => hv j q (x j) (mem_range_self j)⟩

/-- Smooth controls may use the requested velocity pair and the
viscosity. The choice of controls precedes the external force. -/
theorem Circular.steer (p : Circular dom o U V) (hw : FixedWall.Profiles w)
    (hs : Saturating dom (range w)) (hl : 0 < l) (L R : ℝ)
    (x y : C(J,Solenoidal Ω)) (N : C(J,ℝ)) (hn : ∀ j, 0 < N j) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T a b, Window T a b → b-a < δ →
    ∃ u : J → ι → ℝ → ℝ, Controls a b u ∧
      ∀ j, ∀ q : Parameters Ω l L R T, q.ν = N j → ∃ z,
        End q.ν a b (Multiple.drive q.F w (u j)) (x j) z ∧ dist z (y j) < ε := by
  have D := (isCompact_range x.continuous).union (isCompact_range y.continuous)
  obtain ⟨M,hM⟩ := D.exists_bound_of_continuousOn (angular dom).continuous.continuousOn
  obtain ⟨δ,hδ,h⟩ := p.uniform hl L R M (half_pos he)
  refine ⟨δ,hδ,fun T a b hab hd => ?_⟩
  obtain ⟨u,hu,hv⟩ := p.realize hw hs hl L R x y N hn hab (half_pos he)
  refine ⟨u,hu,fun j q hj => ?_⟩
  obtain ⟨z,hz,hc⟩ := hv j q
  rw [← hj] at hc
  refine ⟨z,hz,(dist_triangle _ _ _).trans_lt
    ((add_lt_add hc ?_).trans_eq (add_halves ε))⟩
  rw [jump_error]
  apply h T a b hab hd q
  · rw [← Real.norm_eq_abs]
    exact hM _ (.inl (mem_range_self j))
  · rw [← Real.norm_eq_abs]
    exact hM _ (.inr (mem_range_self j))

end SingleControl.Theorems.Torque
