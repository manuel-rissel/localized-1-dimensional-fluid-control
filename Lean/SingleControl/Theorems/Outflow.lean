module

public import SingleControl.Theorems.InletCone

/-! # Realizing nonnegative inlet multipliers on the whole wall -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough

variable {A Γ E : Set Plane} {T L δ R : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {f : Frame L} {P : Type} [TopologicalSpace P] {φ Q Ht : ℝ → ℝ}
  {π : S → P} {D : P → Correction L T} {J J' : Set ℝ}

omit [TopologicalSpace P] in
/-- The inlet height need only agree with the negative flux on the
nonzero trace. The outlet contributes nothing to the cone. -/
theorem height_exact (hq : Continuous Q) (hφ : Continuous φ)
    (hin : ∀ x, φ x ≠ 0 → Q x = -Ht x ∧ 0 < Ht x) :
    InCone Q φ D ↔ ∀ p, ∀ᵐ t ∂time T,
      ∃ C : ℝ → ℝ, Measurable C ∧ (∀ r, 0 ≤ C r) ∧
        ⇑(D p t) =ᵐ[volume.restrict (Ico (0:ℝ) L)] fun x => φ x * C (Ht x) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hq.continuousOn (s := Icc 0 L))
  have hb : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) L), |Q x| ≤ max B 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico]
      with x hx
    exact (hB x (Ico_subset_Icc_self hx)).trans (le_max_left _ _)
  have hm : MemLp φ 2 (volume.restrict (Ico (0:ℝ) L)) :=
    hφ.continuousOn.memLp_of_subset_isCompact isCompact_Icc measurableSet_Ico Ico_subset_Icc_self
  rw [inCone_iff_shapeDirections]
  simp only [inlet_cone hφ.measurable hm hq.measurable (le_max_right _ _) hb
    (Eventually.of_forall hin)]

theorem height_realization [CompactSpace S] [T2Space S] [CompactSpace P] [T2Space P]
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ)
    (hq : ContDiff ℝ ∞ Q) (hp : Function.Periodic Q L)
    (h₀ : (∫ t in (0:ℝ)..L, Q t) = 0)
    (hφ : ContDiff ℝ ∞ φ) (hper : Function.Periodic φ L)
    (hin : ∀ x, φ x ≠ 0 → Q x = -Ht x ∧ 0 < Ht x)
    (hπ : Continuous π) (hd : Continuous D)
    (hc : ∀ p, ∀ᵐ t ∂time T,
      ∃ C : ℝ → ℝ, Measurable C ∧ (∀ r, 0 ≤ C r) ∧
        ⇑(D p t) =ᵐ[volume.restrict (Ico (0:ℝ) L)] fun x => φ x * C (Ht x))
    (hJ : IsCompact J') (hi : J' ⊆ Ioo 0 T)
    (hoff : ∀ p, ∀ᵐ t ∂time T, t ∉ J' → D p t = 0)
    {w : S → Scalar (interior A)} {F : S → Lp (H (interior A)) 2 (time T)}
    (ha : Cone.Background T T J a) (hw : Continuous w) (hf : Continuous F) (hT : 0 < T) :
    Realized tube dom Q φ a π J D w F :=
  pos_effective band tube dom hq hp h₀ hφ hper hπ hd
    ((height_exact hq.continuous hφ.continuous hin).mpr hc) hJ hi hoff ha hw hf hT

end SingleControl.Theorems
