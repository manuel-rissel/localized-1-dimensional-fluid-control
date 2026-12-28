module
public import SingleControl.AppendixWallEffective

/-! # Realization with arbitrary initial velocities and body forces after free delay -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ E : Set Plane} {T b N K L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ} {s : Switched.Stream}
  {h : Background (interior A) b T a g} {dom : Domain (interior A) Γ}
  {F : S → Lp (H (interior A)) 2 (time T)} {w : S → Scalar (interior A)}
  {v : H1 (interior A)} {I : S → Inputs (interior A) T}
  {l : VelocityInterpolation (interior A) K} {f : Frame L} {tube : Tube f A E δ}
  {m n : ℕ} {P : Type} [TopologicalSpace P] {φ Q : ℝ → ℝ} {q : Switched.Stream}
  {B : Program P m} {π : S → P} {r ε : ℝ} {hr : 0 < r} {Z : S → X (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

variable {D : P → Correction L T} {J J' : Set ℝ}

theorem pos_effective_energy [CompactSpace S] [T2Space S] [CompactSpace P] [T2Space P] {τ : ℝ}
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ)
    (hq : ContDiff ℝ ∞ Q) (hp : Function.Periodic Q L)
    (h₀ : (∫ t in (0:ℝ)..L, Q t) = 0)
    (hφ : ContDiff ℝ ∞ φ) (hper : Function.Periodic φ L)
    (hπ : Continuous π) (hd : Continuous D) (he : InCone Q φ D)
    (hJ : IsCompact J') (hi : J' ⊆ Ioo 0 T)
    (hoff : ∀ p, ∀ᵐ t ∂time T, t ∉ J' → D p t = 0)
    (ha : Cone.Background T T J a)
    {u : S → Solenoidal (interior A)} {F₀ : S → Lp (H (interior A)) 2 (time (τ+T))}
    (hu : Continuous u) (hf : Continuous F₀) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (w : S → Scalar (interior A)) (F : S → Lp (H (interior A)) 2 (time T)),
      Continuous w ∧ Continuous F ∧ (∀ k, Reset.Gap 1 τ (F₀ k) (u k) (w k)) ∧
      (∀ k, ⇑(F k) =ᵐ[time T] fun t => F₀ k (τ+t)) ∧ Realized tube dom Q φ a π J D w F := by
  obtain ⟨W,hW⟩ := Reset.initial_continuous dom one_pos hτ (le_add_of_nonneg_right hT.le)
  obtain ⟨J₀,hJ₀⟩ := JointWall.restrict_drive (interior A) hτ.le hT.le le_rfl
  let w := fun k => W (u k,F₀ k)
  let F := fun k => J₀ (F₀ k)
  have hw : Continuous w := W.continuous.comp (hu.prodMk hf)
  have hF : Continuous F := J₀.continuous.comp hf
  exact ⟨w,F,hw,hF,fun k => hW (u k,F₀ k),fun k => hJ₀ (F₀ k),
    pos_effective band tube dom hq hp h₀ hφ hper hπ hd he hJ hi hoff ha hw hF hT⟩

end SingleControl.AppendixWall
