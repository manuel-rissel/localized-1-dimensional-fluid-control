module
public import SingleControl.Theorems.JointLimitFixed

/-! # One common bound for compact parameter families -/

@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough

variable {Ω : Set Plane} {K P ι : Type} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace P] [CompactSpace P]
  {S O : ℝ} {I : Set ℝ}
  {α : P → ℝ → ℝ} {β : ι → P → ℝ → ℝ}
  {U : P → Lp ℝ 2 (time S)} {R : P → ι → Lp ℝ 2 (time S)}

theorem list_bound (X : C(K,Solenoidal Ω)) (F : C(K,Reset.Drive Ω S))
    (ha : Cone.Background S S I α) (hb : ∀ i k, ∀ t ∈ Icc 0 S, |β i k t| ≤ O)
    (hu : ∀ k, ⇑(U k) =ᵐ[time S] α k) (hr : ∀ k i, ⇑(R k i) =ᵐ[time S] β i k) :
    ∃ C ≥ 0, ∀ k v, ‖(X k).val‖ ≤ C ∧ ‖F k‖ ≤ C ∧ ‖U v‖ ≤ C ∧
      (∀ i, ‖R v i‖ ≤ C) ∧ ∀ t ∈ Icc 0 S, |α v t| ≤ C := by
  have ha' : SmoothFamily α := ⟨fun k => (ha.valid k).smooth,ha.joint⟩
  obtain ⟨B,_,hb'⟩ := ha'.uniform S
  obtain ⟨M,hM,hm⟩ := data_bounds X F
  let N := √(volume.real (Icc (0:ℝ) S) * O^2)
  let D := √(volume.real (Icc (0:ℝ) S) * B^2)
  let C := max M (max B (max N D))
  have hm' : M ≤ C := le_max_left _ _
  have hb'' : B ≤ C := le_max_of_le_right (le_max_left _ _)
  have hn : N ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hd : D ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  exact ⟨C,hM.trans hm',fun k v => ⟨(hm k).1.trans hm',(hm k).2.1.trans hm',
    (scalar_size (hu v) (fun t ht => (hb' v t ht).1)).trans hd,
    fun i => (scalar_size (hr v i) (hb i v)).trans hn,
    fun t ht => (hb' v t ht).1.trans hb''⟩⟩

end SingleControl.Clock
