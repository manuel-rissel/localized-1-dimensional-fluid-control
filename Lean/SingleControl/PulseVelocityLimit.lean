module

public import SingleControl.PulsePacketLimit
public import SingleControl.PulseTestStream

/-!
# The velocity contribution of ordinary packets

In the velocity equation the limit has the positive sign in front of
the pairing with the outward normal derivative.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {L δ R x y : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L} {Y : Plane → Plane}
  {φ : Fin m → ℝ → ℝ} {ξ : Plane → ℝ} {d : ListData m} {ρ : ℝ → ℝ}
  {κ : Type*} {l : Filter κ} {N : κ → ℕ} {h : κ → ℝ}

theorem Tube.velocity_packets (T : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hwξ : ∀ x ∈ frontier A, ξ x = 0)
    (hs : Solvable f A Y d φ δ) (hg : ∀ j, Continuous (d.rate j)) (hr : Continuous ρ)
    (hR : 0 ≤ R) (hb : ∀ t ∈ Icc x y, |ρ t| ≤ R)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h l (𝓝 0))
    (u : ∀ n, Fin (N n) × Fin m → Flow)
    (hu : ∀ᶠ n in l, ∀ a, ForSlot f A Y (φ a.2) (d.slots x (h n) (h₀ n) a) (u n a))
    (P : ∀ n, Fin (N n) × Fin m → Scalar (interior A))
    (hP : ∀ᶠ n in l, ∀ a, ⇑(P n a) =ᵐ[volume.restrict (interior A)]
      u n a (ListData.ending x (h n) a)) :
    Tendsto (fun n => ∑ a : Fin (N n) × Fin m, ρ (ListData.ending x (h n) a) *
      ⟪recover dom (P n a),recover dom (T.laplaceTest (hξ.of_le (by simp)))⟫_ℝ) l
      (𝓝 (traceIntegral f Y d φ ξ ρ x y)) := by
  refine (T.weighted_packets hY hφ hper hξ hwξ hs hg hr hR hb h₀ hn ht u hu).congr' ?_
  filter_upwards [hP] with n hp
  apply Finset.sum_congr rfl
  intro a _
  rw [T.packet_sign dom _ hwξ (hp a),mul_neg,neg_mul]

end SingleControl.Pulse.Cartesian
