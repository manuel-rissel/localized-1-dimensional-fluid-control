module
public import SingleControl.ClockSignals
public import SingleControl.MeshRealization
public import SingleControl.CalibrationTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Real control trials for the chosen signed mesh -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 700000

variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

open SingleControl.Signed (driftTrain wallTrain gamma gamma_smooth gamma_supported)
variable {d M : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}
open Planar.ArcControl SingleControl.JointWall
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {g₀ g₁ g' : Signals c T} {L : Type} [TopologicalSpace L]
  {D : K → ℝ → ℝ}

open SingleControl.Mesh
variable {η ε : ℝ} {dom : Domain Ω Γ} {Y : H Ω}
  {Q : Scalar Ω →L[ℝ] Scalar Ω}
  [CompactSpace K] [T2Space K] [CompactSpace L] [T2Space L]

variable (m : Timing T a b h ρ σ)
include m

theorem Timing.trial (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (hχ : Measurable χ) (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] φ)
    (h₁ : ⇑q₁ =ᵐ[Cone.Inlet.ds c] fun y => φ y * χ (p.u y))
    (hw : Calibration.Preparation w) (ha : Cone.Background T T I A)
    (hd : Continuous (fun z : K × ℝ => D z.1 z.2))
    (ham : ∀ k i x, |weights σ (D k) i * χ x| ≤ 1)
    (hM : 0 ≤ M) (hB : ∀ k t, t ∈ Icc 0 T → |A k t| ≤ M)
    (hr : ρ = R*h) (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (hη : 0 < η) (hε : 0 < ε)
    (hs : 2*(netCost a b κ R w + n*(4*ρ^2)*M) < η/2)
    (hk : Mesh.Kick dom c Y φ Q (-(κ*h)) (κ*h))
    (X : C(L,Solenoidal Ω)) (F : C(L,Reset.Drive Ω T)) :
    ∃ (Z : C(L × K,Scalar Ω)) (g g₀ : C(K,Signals c T)),
      Calibration.Trial dom c Y φ X F A Z η ε ∧
      (∀ k, ∀ᵐ t ∂time T, g₀ k t = level T a ρ (netCost a b κ R w) σ (A k) t • q₀) ∧
      (∀ k, ∀ᵐ t ∂time T, g k t = g₀ k t + extra w σ (weights σ (D k)) t • q₁) ∧
      (∀ l k, ReadsKicked dom Y (X l) (F l)
        (program T a ρ (netCost a b κ R w) σ w (A k)) (g k) (ends σ) Q (Z (l,k))) := by
  let d := netCost a b κ R w
  obtain ⟨G,H,J,hG,hJ,hj,hH,he⟩ := signals (a := a) (ρ := ρ) (D := D)
    hw ha hφ hχ h₀ h₁ hd ham d
  have hu := m.valid hw ha d
  have hv := Mesh.realization dom hY hφ hne m.time_pos (half_pos hη) hε X F
    hu G J hG hJ hj (ends σ) m.mono (fun i => ⟨m.inside i,m.free hw I i⟩)
    (mul_nonneg hκ m.step.le) hk
  refine hv.1.elim fun Z hZ => hv.2.elim fun B hBr => ?_
  refine ⟨Z,G+J,H,?_,hH,he,hZ⟩
  refine ⟨n,ends σ,Q,-(κ*h),κ*h,η/2,_,B,G+J,hBr,fun y =>
    m.cancel hr hw (ha.valid y).smooth.continuous κ,?_,hZ⟩
  intro y t
  rw [clamped (hu.valid y) m.time_pos.le t,clamped (ha.valid y) m.time_pos.le t]
  have ht : max 0 (min t T) ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le m.time_pos.le (min_le_right _ _)⟩
  have hi := m.bound hr hw hκ hR (ha.valid y).smooth.continuous hM (hB y) ht
  rw [add_right_comm]
  exact (add_lt_add_left (hi.trans_lt hs) _).trans_le (by linarith)

end SingleControl.Clock
