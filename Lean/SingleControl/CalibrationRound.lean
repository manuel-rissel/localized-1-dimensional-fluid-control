module
public import SingleControl.CalibrationAttempt
public import SingleControl.CollarMesh
public import SingleControl.ClockSpacing
public import SingleControl.SignedGridSequence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Selection of physical experiments for moving parameters -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000

open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {K₀ P : Type} [TopologicalSpace K₀] [TopologicalSpace P]
  {X : C(K₀,Solenoidal (interior A))} {J : C(K₀,Reset.Drive (interior A) T)}
  {α₀ β₀ : P → ℝ → ℝ} {φ ψ : ℝ → ℝ} {η ε : ℝ}
  {G : C(P,Signals c T)} {Z : C(K₀ × P,Scalar (interior A))}
  {U R : P → Lp ℝ 2 (time T)}
  {h γ κ C₀ C₁ C₂ R₁ R₂ err : ℝ} {m : ℕ} {p : Fin m → Slot}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)} {v : Scalar (interior A)}

variable {α₁ : P → ℝ → ℝ} {B₁ : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

/-- One effective family and physical kicked families approaching it at one fixed angle. -/
structure Round (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K)
    (a b s μ : ℝ) (X : C(K₀,Solenoidal (interior A))) (J : C(K₀,Reset.Drive (interior A) T))
    (y z : Cone.Rough.BoundaryData c) (Y : H (interior A)) (φ : ℝ → ℝ)
    (α₀ β₀ : P → ℝ → ℝ) (U R : P → Lp ℝ 2 (time T))
    (G : C(P,Signals c T)) (Z : C(K₀ × P,Scalar (interior A)))
    (B₁ : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T) (M N : Scalar (interior A) →L[ℝ] H (interior A)) (η ε bound : ℝ) where
  e : Wall L
  size : ‖e‖ ≤ bound
  D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T
  transport : Transported D (window a b μ M N)
  solution : ∀ u : K₀ × P, Answer tube dom l s (X u.1) (J u.1) y z (U u.2) (R u.2) (B₁ u.2) D e
  kicked : ℕ → K₀ × P → Scalar (interior A)
  trial : ∀ n, Trial dom c Y φ X J α₀ (kicked n) η (ε/3)
  limit : ∀ p : ℕ → ℕ, Tendsto p atTop atTop → ∀ u v, Along X J α₀ β₀ G Z a b u v →
    Tendsto (fun n => kicked (p n) (u n)) atTop (𝓝 (solution v).endValue)

theorem approach {X : Type} [NormedAddCommGroup X] {u v : ℕ → X} {x : X} {e : ℕ → ℝ}
    (h : ∀ n, ‖u n - v n‖ ≤ e n) (he : Tendsto e atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) := by
  have hd : Tendsto (fun n => u n-v n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) h he)
  simpa only [zero_add,sub_add_cancel] using hd.add hv

def Varies (α : P → ℝ → ℝ) (U : P → Lp ℝ 2 (time T)) : Prop :=
  ∀ (u : ℕ → P) v, TendstoUniformlyOn (fun i => α (u i)) (α v) atTop (Icc 0 T) →
    Tendsto (fun i => U (u i)) atTop (𝓝 (U v))

end SingleControl.Calibration
