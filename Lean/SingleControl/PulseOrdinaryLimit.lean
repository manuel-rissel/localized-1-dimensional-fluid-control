module

public import SingleControl.PulseFluxLimit
public import SingleControl.PulseVelocityLimit

/-!
# Combined impulse contribution for ordinary scalar pulses

In the time-tested velocity equation the weighted jumps enter positively
and the extra flux against the test gradient is subtracted. With identity
transport of the old fluid the result converges to the wall expression.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {L δ R x y T Δ C K : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {ξ : Plane → ℝ} {d : ListData m} {ρ : ℝ → ℝ}
  {N : ℕ → ℕ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)}

def Auxiliary.impulse {ι : Type*} [Fintype ι] {p : ι → Slot} {h : ℝ}
    {V : ℝ → Scalar (interior A)} (q : Auxiliary dom T Δ h C p V)
    (ρ : ℝ → ℝ) (w : Scalar (interior A)) (G : H (interior A)) :=
  (∑ i, ρ (p i).stop * jumpPair dom q.old q.moved q.incoming w i) - q.testedFlux ρ G

theorem Tube.ordinary_impulse (tube : Tube f A E δ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hwξ : ∀ x ∈ frontier A, ξ x = 0)
    (hs : Solvable f A Y d φ δ) (hg : ∀ j, Continuous (d.rate j))
    (hx : 0 ≤ x) (hy : y ≤ T) (hT : 0 ≤ T)
    (hr : Continuous ρ) (hr' : ∀ t ∈ Icc 0 T, |ρ t| ≤ R)
    (hl : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → |ρ t - ρ s| ≤ K * (t-s))
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (q : ∀ n, Auxiliary dom T Δ (h n) C (d.slots (n := N n) x (h n) (h₀ n)) (Z n))
    (hvel : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hW : ∀ n, (q n).W = (q 0).W) (hid : ∀ n, (q n).moved = (q n).old)
    (u : ∀ n, Fin (N n) × Fin m → Flow)
    (hu : ∀ᶠ n in atTop, ∀ a, ForSlot f A Y (φ a.2) (d.slots x (h n) (h₀ n) a) (u n a))
    (hP : ∀ᶠ n in atTop, ∀ a, ⇑((q n).incoming a) =ᵐ[volume.restrict (interior A)]
      u n a (ListData.ending x (h n) a)) (G : H (interior A)) :
    Tendsto (fun n => (q n).impulse ρ (tube.laplaceTest (hξ.of_le (by simp))) G)
      atTop (𝓝 (traceIntegral f Y d φ ξ ρ x y)) := by
  have hR := (abs_nonneg _).trans (hr' 0 (left_mem_Icc.mpr hT))
  have hj := tube.velocity_packets dom hY hφ hper hξ hwξ hs hg hr hR
    (fun t h => hr' t (Icc_subset_Icc hx hy h)) h₀ hn ht u hu (fun n => (q n).incoming) hP
  have hf := Auxiliary.flux_vanishes q hT ht hvel hW hr hr' hl G
  have he := hj.sub hf
  rw [sub_zero] at he
  refine he.congr' (Eventually.of_forall (fun n => ?_))
  unfold Auxiliary.impulse
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [jumpPair,hid n,map_add,add_sub_cancel_left]
  rfl

end SingleControl.Pulse.Cartesian
