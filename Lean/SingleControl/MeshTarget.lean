module
public import SingleControl.MeshRead

/-! # The uniform approximation required at a fixed mesh -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

/-- A single prescribed motion can be implemented inside every free time window.
Its primitive at the end is exact. -/
def Kick (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (Q : Scalar Ω →L[ℝ] Scalar Ω) (w e : ℝ) : Prop :=
  ∀ {a d T η ε : ℝ}, 0 ≤ a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)),
    ∃ r ∈ Ioo 0 d, ∃ β, Piece a (a+r) w (e+η) β ∧
      ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+r) (F k) β
        (recover dom (X k)) (Z k) ∧ ‖Z k - Q (X k)‖ < ε

def RealizesKicked (dom : Domain Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (A : L → ℝ → ℝ)
    (G : C(L,Signals c T)) (τ : Fin n → ℝ) (Q : Scalar Ω →L[ℝ] Scalar Ω)
    (w e : ℝ) (B : L → ℝ → ℝ) (η ε : ℝ) : Prop :=
  (∃ J : Set ℝ, Cone.Background T T J B) ∧
  (∀ y, Pulse.primitive (B y) T = Pulse.primitive (A y) T + n*w) ∧
  (∀ y t, |Pulse.primitive (B y) t - Pulse.primitive (A y) t| ≤ n*e+η) ∧
  ∀ k y g, JointTrace c φ (B y) g → ∀ z q,
    Reads dom Y (X k) (F k) (B y) g z →
    ReadsKicked dom Y (X k) (F k) (A y) (G y) τ Q q → ‖z-q‖ < ε

def Realization (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (φ : ℝ → ℝ) : Prop :=
  ∀ {T η ε : ℝ}, 0 < T → 0 < η → 0 < ε →
  ∀ {K L : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L],
    ∀ (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) {I : Set ℝ} {A : L → ℝ → ℝ},
    Cone.Background T T I A → ∀ G D : C(L,Signals c T),
    (∀ y, JointTrace c φ (A y) (G y)) →
    (∀ y, ∀ᵐ t ∂time T, D y t ∈ (Cone.Inlet.directions p φ).carrier) →
    (∀ y, ∀ᵐ t ∂time T, t ∉ I → D y t = 0) →
    ∀ {n : ℕ} (τ : Fin n → ℝ), StrictMono τ → (∀ i, τ i ∈ Ioo 0 T ∧ τ i ∉ I) →
    ∀ {Q w e}, 0 ≤ e → Kick dom c Y φ Q w e →
    (∃ Z : C(K × L,Scalar Ω), ∀ k y,
      ReadsKicked dom Y (X k) (F k) (A y) ((G+D) y) τ Q (Z (k,y))) ∧
    ∃ B, RealizesKicked dom Y φ X F A (G+D) τ Q w e B η ε

end SingleControl.Mesh
