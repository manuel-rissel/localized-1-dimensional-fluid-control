module
public import SingleControl.LabelMesh

/-! # The endpoint of a complete comparison mesh -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}
variable {Y Z} {b b' t' q M M' N ρ ρ' B ε η ι : ℝ} {H I : Set Plane}
  {a : Plane → ℝ → Plane} {x y z : Scalar Ω}

variable {n : ℕ}

theorem Chain.read (h : Chain Ω I Y Z R d σ q x M n z M')
    (hg : Guard Y Z Ω I C H T R r d) (hl : Uniform Y Z T R L) (hs : Sample H f M N)
    (hm : Mesh T r d L N σ q η n) (he : 0 ≤ ε)
    (hx : Tracks (thickening r C) x f B M ε) :
    Tracks (Z.Φ (-T) ⁻¹' C) z (f ∘ Z.Φ (-T)) (B+η) M' (ε+η) := by
  have hi : label Y Z 0 0 = id := by
    funext x
    simp [label,Y.identity,Z.identity]
  have hi' : Tracks (region Y Z 0 0 C r) x (f ∘ label Y Z 0 0) B M ε := by
    rw [region,hi]
    exact hx
  have hh := h.transport hg hl hs ⟨hm.positive.le,hm.clearance⟩ he
    ⟨hm.width_pos.le,hm.narrow⟩ hm.unit hi' hm.duration.le
  have ht : label Y Z T 0 = Z.Φ (-T) := funext (label_zero Y Z T)
  rw [hm.duration,region,ht] at hh
  apply (hh.enlarge (add_le_add le_rfl hm.energy) le_rfl (add_le_add le_rfl hm.uniform)).restrict
  intro y hy
  exact mem_thickening_iff.mpr ⟨_,hy,by simpa using hm.reserve⟩

theorem initial_track (x u : Scalar Ω) (hs : Sample H f M N)
    (hu : ⇑u =ᵐ[volume.restrict Ω] f) :
    Tracks E x f ‖x-u‖ M 0 := by
  refine ⟨u,le_rfl,hu.mono (fun y h => h.symm ▸ (hs.2 y).1),?_⟩
  filter_upwards [hu] with y hy
  simp [hy]

end SingleControl.Reversal
