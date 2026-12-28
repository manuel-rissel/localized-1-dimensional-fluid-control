module

public import SingleControl.PulseEffective

/-!
# Cumulative impulse limit on the full energy test space

In the ordinary case the old fluid is left in place. For each time,
each energy test and each fixed gradient field the cumulative jump
minus the extra flux converges to the integrated wall input.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {L δ x y T Δ C : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {N : ℕ → ℕ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)}

theorem Tube.ordinary_prefix (tube : Tube f A E δ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y d φ δ) (hg : ∀ j, Continuous (d.rate j))
    (hx : 0 ≤ x) (hT : 0 ≤ T)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (q : ∀ n, Auxiliary dom T Δ (h n) C (d.slots (n := N n) x (h n) (h₀ n)) (Z n))
    (hvel : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hW : ∀ n, (q n).W = (q 0).W) (hid : ∀ n, (q n).moved = (q n).old)
    (u : ∀ n, Fin (N n) × Fin m → Flow)
    (hu : ∀ᶠ n in atTop, ∀ a, ForSlot f A Y (φ a.2) (d.slots x (h n) (h₀ n) a) (u n a))
    (hP : ∀ᶠ n in atTop, ∀ a, ⇑((q n).incoming a) =ᵐ[volume.restrict (interior A)]
      u n a (ListData.ending x (h n) a)) :
    ∃ D : Fin m → Scalar (interior A) →L[ℝ] ℝ,
      (∀ j, WallFunctional tube Y d φ j (D j)) ∧
      MemLp (wallLoad d D x y) 2 (volume.restrict (Icc 0 T)) ∧
      ∀ τ ∈ Icc 0 T, ∀ w : Scalar (interior A), ∀ G : H (interior A),
        Tendsto (fun n => (q n).prefixJump τ w - (q n).prefixFlux τ G)
          atTop (𝓝 (∫ t in Ioc 0 τ, wallLoad d D x y t w)) := by
  choose D hd using fun j => (tube.response_functional dom hY hφ hper hs j).exists
  refine ⟨D,hd,wallLoad_memLp hg,?_⟩
  intro τ hτ w G
  have hf := Auxiliary.prefix_vanishes q hT ht hτ.1 hvel hW G
  have hj : Tendsto (fun n => (q n).prefixJump τ w) atTop (𝓝 (wallPrimitive d D x y τ w)) := by
    apply Auxiliary.prefix_dense q hid
    intro a
    obtain ⟨ξ,hξ,hz,he⟩ := tube.test_stream dom a
    rw [← he,wallPrimitive_smooth tube hd hg _ _ _ hξ hz]
    refine (tube.prefix_packets dom hY hφ hper hξ hz hs hg h₀ hn ht u hu
      (fun n => (q n).incoming) hP τ).congr' ?_
    filter_upwards with n
    rw [(q n).prefix_identity (hid n)]
    rfl
  rw [← wallPrimitive_apply hg hx]
  simpa using hj.sub hf

end SingleControl.Pulse.Cartesian
