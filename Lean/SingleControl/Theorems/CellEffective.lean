module

public import SingleControl.Theorems.CellCone
public import SingleControl.AppendixWallEffectiveEnergy

/-! # Time-dependent wall corrections using the cone of pulse shapes -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough

variable {A Γ E : Set Plane} {T L δ R : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {f : Frame L} {P : Type} [TopologicalSpace P] {φ Q : ℝ → ℝ}
  {π : S → P} {D : P → Correction L T} {J J' : Set ℝ}

omit [TopologicalSpace P] in
theorem inCone_iff_shapeDirections :
    InCone Q φ D ↔ ∀ p, ∀ᵐ t ∂time T, D p t ∈ closure (Cone.ClosedCone.sums
      (shapeDirections (volume.restrict (Ico (0:ℝ) L)) Q φ)) := by
  simp only [InCone,shapeDirections_eq]

/-- Realize the correction using a common time support and a single scalar
profile. The time-dependent hypothesis uses the normalized generators of A.9. -/
theorem shape_effective_energy [CompactSpace S] [T2Space S] [CompactSpace P] [T2Space P] {τ : ℝ}
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ)
    (hq : ContDiff ℝ ∞ Q) (hp : Function.Periodic Q L)
    (h₀ : (∫ t in (0:ℝ)..L, Q t) = 0)
    (hφ : ContDiff ℝ ∞ φ) (hper : Function.Periodic φ L)
    (hπ : Continuous π) (hd : Continuous D)
    (he : ∀ p, ∀ᵐ t ∂time T, D p t ∈ closure (Cone.ClosedCone.sums
      (shapeDirections (volume.restrict (Ico (0:ℝ) L)) Q φ)))
    (hJ : IsCompact J') (hi : J' ⊆ Ioo 0 T)
    (hoff : ∀ p, ∀ᵐ t ∂time T, t ∉ J' → D p t = 0)
    (ha : Cone.Background T T J a)
    {u : S → Solenoidal (interior A)} {F₀ : S → Lp (H (interior A)) 2 (time (τ+T))}
    (hu : Continuous u) (hf : Continuous F₀) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (w : S → Scalar (interior A)) (F : S → Lp (H (interior A)) 2 (time T)),
      Continuous w ∧ Continuous F ∧ (∀ k, Reset.Gap 1 τ (F₀ k) (u k) (w k)) ∧
      (∀ k, ⇑(F k) =ᵐ[time T] fun t => F₀ k (τ+t)) ∧ Realized tube dom Q φ a π J D w F := by
  exact pos_effective_energy band tube dom hq hp h₀ hφ hper hπ hd
    (inCone_iff_shapeDirections.mpr he) hJ hi hoff ha hu hf hτ hT

end SingleControl.AppendixWall
