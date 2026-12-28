module

public import SingleControl.PulsePhysicalLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limit of the physical vorticity endpoints

The ordinary packet train acts directly on the physical equation.
Its vorticity agrees with the remainder at both ends.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 3200000

variable {L δ x y T Δ C K M A₀ B₀ : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {N : ℕ → ℕ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)} {l : VelocityInterpolation (interior A) K}
  {X₀ : H (interior A)} {F : Load (interior A) T}
  {b : ℝ} {body : Lp (H (interior A)) 2 (time T)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}

private theorem radius_small {r a : ℝ} (m : ℕ) (d : ListData m)
    (hr : 0 < r) (hf : d.Fine r) {n : ℕ} (i : Fin n × Fin m) :
    (d.slots a r hr i).r ≤ 1 := by
  have hs : ListData.spacing m r ≤ 1 := by
    unfold ListData.spacing
    rw [div_le_iff₀ (by positivity)]
    linarith [hf.1,Nat.cast_nonneg (α := ℝ) m]
  nlinarith [d.duration a hr hf i]

theorem Tube.physical_terminal (tube : Tube f A E δ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y d φ δ) (hg₀ : ∀ j, Continuous (d.rate j))
    (hx : 0 ≤ x) (hb₀ : 0 < b) (hy : y < b) (ht' : b < T)
    (hfree : ∀ w, BodyOnly b (F+B w) body)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (hf : ∀ n, d.Fine (h n)) (J : ℕ → Load (interior A) T)
    (q : ∀ n, PhysicalData dom T (lag m) (h n) A₀ C M
      (d.slots (n := N n) x (h n) (h₀ n)) (Z n) (J n))
    (hf₀ : ∀ n, BodyWall (q n).F (q n).g F) (hd : ∀ n, DriftLoad (q n).Y B)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : 0 ≤ A₀) (hs₀ : T-Δ ≤ x)
    (hstart : ∀ n, recover dom (Z n 0) = X₀)
    (hW : ∀ n, (q n).lift = (q 0).lift)
    (hu : ∀ᶠ n in atTop, ∀ i, ForSlot f A Y (φ i.2) (d.slots x (h n) (h₀ n) i)
      ((q n).flow i))
    (hB : Bounded B B₀) :
    ∃ (D : Fin m → Scalar (interior A) →L[ℝ] ℝ) (G : Load (interior A) T)
        (w : V (interior A) T) (W : ℝ → H (interior A)) (z : X (interior A)),
      (∀ j, WallFunctional tube Y d φ j (D j)) ∧ Effective d D x y G ∧
      Path l 1 X₀ w (F+G+B w) W ∧ val (interior A) z = W T ∧
      Tendsto (fun n => reconstruction dom.curl_bijective (Z n T)) atTop (𝓝 z) := by
  have pk (n : ℕ) := d.packed (h₀ n) (hf n) hx hs₀ ((hn n).trans_le (hy.trans ht').le)
  have hv (n : ℕ) := (q n).corrected l (hf₀ n) (hd n) hc hm (mul_pos (lag_pos m) (h₀ n)).le
    (pk n) (radius_small m d (h₀ n) (hf n))
  choose v a ha' using hv
  let Z' (n : ℕ) := remainder (d.slots (n := N n) x (h n) (h₀ n)) (q n).Q (Z n)
  have hx' (n : ℕ) : recover dom (Z' n 0) = X₀ :=
    (congrArg (recover dom) (remainder_zero (pk n) _ _)).trans (hstart n)
  have hw (n : ℕ) : (a n).W = (a 0).W :=
    ((ha' n).1.trans (hW n)).trans (ha' 0).1.symm
  have hu' : ∀ᶠ n in atTop, ∀ i, ForSlot f A Y (φ i.2) (d.slots x (h n) (h₀ n) i)
      ((a n).flow i) := by
    filter_upwards [hu] with n hn
    rw [(ha' n).2]
    exact hn
  have he := tube.local_terminal (Z := Z') hY hφ hper hs hg₀ hx hb₀ hy ht' hfree
    h₀ hn ht v a hc hm ha hs₀ hx' hw hu' hB
  obtain ⟨D,G,w,W,z,hD,hG,path,hz,hlim⟩ := he
  refine ⟨D,G,w,W,z,hD,hG,path,hz,hlim.congr' ?_⟩
  exact Eventually.of_forall (fun n => congrArg (reconstruction dom.curl_bijective)
    (remainder_end (pk n) _ _))

end SingleControl.Pulse.Cartesian
