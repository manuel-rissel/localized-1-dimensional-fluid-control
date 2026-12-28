module
public import SingleControl.CalibrationTracks
public import SingleControl.PulseTracks
public import SingleControl.ConeHeatRestrict
public import SingleControl.MeshTarget
public import SingleControl.JointWallAvailable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Availability from two successive families of physical trials -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.JointWall SingleControl.Cone.Rough SingleControl.Mesh Planar.ArcControl
open scoped InnerProductSpace
set_option maxHeartbeats 1100000

variable {Ω Γ : Set Plane} {T η ε : ℝ} {c : Arcs Ω Γ} {dom : Domain Ω Γ}
  {Y : H Ω} {φ ψ : ℝ → ℝ} {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {f : C(K,Reset.Drive Ω T)}
  {A : L → ℝ → ℝ} {G : C(L,Signals c T)}

variable {D : L → ℝ → ℝ} {I J : Set ℝ} {a b s : ℝ}
  {Z : C(K × L,Scalar Ω)}

open SingleControl.Pulse.Cartesian (Tracks)

def TwoLimits (dom : Domain Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (X : C(K,Solenoidal Ω)) (f : C(K,Reset.Drive Ω T))
    (A D : L → ℝ → ℝ) (G : C(L,Signals c T)) (Z : C(K × L,Scalar Ω))
    (a b η ε : ℝ) : Prop :=
  ∃ (W : ℕ → K × L → Scalar Ω) (Q : ℕ → ℕ → K × L → Scalar Ω),
    (∀ p : ℕ → ℕ, Tendsto p atTop atTop → ∀ u v, Along X f A D G Z a b u v →
      Tendsto (fun n => W (p n) (u n)) atTop (𝓝 (Z v))) ∧
    ∀ᶠ j in atTop, (∀ᶠ n in atTop, Trial dom c Y φ X f A (Q j n) η (ε/3)) ∧
      ∀ p : ℕ → ℕ, Tendsto p atTop atTop → ∀ u v, Along X f A D G Z a b u v →
        Tendsto (fun n => Q j (p n) (u n)) atTop (𝓝 (W j v)) ∧
        Tendsto (fun n => W j (u n)) atTop (𝓝 (W j v))

theorem TwoLimits.realizes [CompactSpace K] [CompactSpace L]
    (hε : 0 < ε) (ha : Cone.Background T T I A) (hd : Cone.Background T T J D)
    (ht : ∀ k y q, Reads dom Y (X k) (f k) (A y) (G y) q ↔ q = Z (k,y))
    (h : TwoLimits dom Y φ X f A D G Z a b η ε) :
    ∃ B, Realizes dom Y φ X f A G B η ε := by
  obtain ⟨W,Q,hw,hq⟩ := h
  have hh := along_tracks ha hd X f G Z a b
  exact realizes_two_limits (W := W) (Q := Q) hε (fun k y q => (ht k y q).mp)
    (following hh (fun p hp u v hu => ⟨hw p hp u v hu,hu.value⟩))
    (hq.mono fun _ h => following hh h.2) (hq.mono fun _ h => h.1)

theorem availability {p : Densities c} (hY : ProfileLift p Y)
    (build : ∀ {T η ε : ℝ}, 0 < T → 0 < η → 0 < ε →
      ∀ {K L : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
        [TopologicalSpace L] [CompactSpace L] [T2Space L]
        (X : C(K,Solenoidal Ω)) (f : C(K,Reset.Drive Ω T)) (A D : L → ℝ → ℝ)
        (G : C(L,Signals c T)) (Z : C(K × L,Scalar Ω)) {I J : Set ℝ} {a b : ℝ},
      Cone.Background T T I A → Cone.Background T T J D → 0 < a → a < b → b < T →
      I ∪ J ⊆ Ioo a b →
      (∀ y, ∀ᵐ t ∂time T, ⇑(G y t) =ᵐ[Cone.Inlet.ds c]
        fun r => A y t * φ r + D y t * ψ r) →
      (∀ k y q, Reads dom Y (X k) (f k) (A y) (G y) q ↔ q = Z (k,y)) →
      TwoLimits dom Y φ X f A D G Z a b η ε) :
    Available dom c Y φ ψ := by
  intro T η ε hT hη hε K L _ _ _ _ _ _ X f A D I J ha hd G hg
  have hi := union_subset ha.inner hd.inner
  rw [sub_self] at hi
  obtain ⟨a,b,h₀,h₁,h₂,hj⟩ := Cone.Passive.compact_window hT (ha.compact.union hd.compact) hi
  obtain ⟨Z,hz⟩ := target_family hY ha hd hj (h₀.trans h₁).le h₂ hg dom X f
  exact (build hT hη hε X f A D G Z ha hd h₀ h₁ h₂ hj hg hz).realizes hε ha hd hz

end SingleControl.Calibration
