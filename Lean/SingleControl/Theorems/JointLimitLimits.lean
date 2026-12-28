module
public import SingleControl.Theorems.JointLimitTracks

/-! # Removing the mesh and then the angle on compact parameter spaces -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace


open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {y : Cone.Rough.BoundaryData c}
  {u : Lp ℝ 2 (time T)} {Y : H (interior A)} {α : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {ι : Type} [Fintype ι] {z : ι → Cone.Rough.BoundaryData c} {e : ι → Wall L}
  {r : ι → Lp ℝ 2 (time T)} {β : ι → ℝ → ℝ}

variable {K₀ P : Type} [TopologicalSpace K₀] [TopologicalSpace P]
  {X₀ : C(K₀,Solenoidal (interior A))} {J : C(K₀,Reset.Drive (interior A) T)}
  {α₀ α₁ : P → ℝ → ℝ} {β₀ : ι → P → ℝ → ℝ} {φ : ℝ → ℝ} {η ε : ℝ}
  {G : C(P,Signals c T)} {Z : C(K₀ × P,Scalar (interior A))}
  {U : P → Lp ℝ 2 (time T)} {R : P → ι → Lp ℝ 2 (time T)}
  {B₁ : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {C' W₀ W₁ : ℝ}

open SingleControl.JointWall

def ListLimits (c : Arcs (interior A) Γ) (dom : Domain (interior A) Γ) (Y : H (interior A)) (φ : ℝ → ℝ)
    (X₀ : C(K₀,Solenoidal (interior A))) (J : C(K₀,Reset.Drive (interior A) T))
    (α₀ : P → ℝ → ℝ) (β₀ : ι → P → ℝ → ℝ)
    (Z : C(K₀ × P,Scalar (interior A))) (a b η ε : ℝ) : Prop :=
  ∃ (W : ℕ → K₀ × P → Scalar (interior A)) (Q : ℕ → ℕ → K₀ × P → Scalar (interior A)),
    (∀ p : ℕ → ℕ, Tendsto p atTop atTop → ∀ u v, AlongList X₀ J α₀ β₀ a b u v →
      Tendsto (fun n => W (p n) (u n)) atTop (𝓝 (Z v))) ∧
    ∀ᶠ j in atTop, (∀ᶠ n in atTop, Trial dom c Y φ X₀ J α₀ (Q j n) η (ε/3)) ∧
      ∀ p : ℕ → ℕ, Tendsto p atTop atTop → ∀ u v, AlongList X₀ J α₀ β₀ a b u v →
        Tendsto (fun n => Q j (p n) (u n)) atTop (𝓝 (W j v)) ∧
        Tendsto (fun n => W j (u n)) atTop (𝓝 (W j v))

theorem ListLimits.realizes [CompactSpace K₀] [CompactSpace P] {I : Set ℝ}
    (hε : 0 < ε) (ha : Cone.Background T T I α₀)
    (hd : ∀ i, Continuous (fun z : P × ℝ => β₀ i z.1 z.2))
    (ht : ∀ k y q, Reads dom Y (X₀ k) (J k) (α₀ y) (G y) q → q = Z (k,y))
    (h : ListLimits c dom Y φ X₀ J α₀ β₀ Z a b η ε) :
    ∃ B, Realizes dom Y φ X₀ J α₀ G B η ε := by
  obtain ⟨W,Q,hw,hq⟩ := h
  have hh := list_tracks ha hd X₀ J a b
  exact realizes_two_limits (W := W) (Q := Q) hε ht
    (following (hh.and (Tracks.image Z.continuous))
      (fun p hp u v hu => ⟨hw p hp u v hu.1,hu.2⟩))
    (hq.mono fun _ h => following hh h.2) (hq.mono fun _ h => h.1)

end SingleControl.Calibration
