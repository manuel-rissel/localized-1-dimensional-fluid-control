module

public import SingleControl.PulseFixedTerminal
public import SingleControl.PulseLocalFamily
import Mathlib.Tactic.Positivity

/-!
# Terminal convergence of local lifted ordinary paths

The assumptions refer to the local balances and the passive solutions.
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

theorem Tube.local_terminal (tube : Tube f A E δ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y d φ δ) (hg₀ : ∀ j, Continuous (d.rate j))
    (hx : 0 ≤ x) (hb₀ : 0 < b) (hy : y < b) (ht' : b < T)
    (hfree : ∀ w, BodyOnly b (F+B w) body)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (v : ℕ → V (interior A) T)
    (q : ∀ n, LocalPath dom T (lag m) (h n) A₀ C M
      (d.slots (n := N n) x (h n) (h₀ n)) (Z n) l (F+B (v n)) (v n))
    (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : 0 ≤ A₀) (hs₀ : T-Δ ≤ x)
    (hstart : ∀ n, recover dom (Z n 0) = X₀)
    (hW : ∀ n, (q n).W = (q 0).W)
    (hu : ∀ᶠ n in atTop, ∀ i, ForSlot f A Y (φ i.2) (d.slots x (h n) (h₀ n) i)
      ((q n).flow i))
    (hB : Bounded B B₀) :
    ∃ (D : Fin m → Scalar (interior A) →L[ℝ] ℝ) (G : Load (interior A) T)
        (w : V (interior A) T) (W : ℝ → H (interior A)) (z : X (interior A)),
      (∀ j, WallFunctional tube Y d φ j (D j)) ∧ Effective d D x y G ∧
      Path l 1 X₀ w (F+G+B w) W ∧ val (interior A) z = W T ∧
      Tendsto (fun n => reconstruction dom.curl_bijective (Z n T)) atTop (𝓝 z) := by
  obtain ⟨k,H,a,hw,hi,hp⟩ :=
    LocalPath.prepare dom hc hm ha hx hs₀ (hy.trans ht').le h₀ hn ht v q
  have hh := tendsto_add_atTop_nat k
  have he (n : ℕ) : (a n).W = (a 0).W :=
    ((hw n).trans (hW _)).trans ((hw 0).trans (hW _)).symm
  have hβ : 0 ≤ LocalPath.sampleFactor (lag m) A₀ := by
    have := lag_pos m
    unfold LocalPath.sampleFactor
    positivity
  simpa only [tendsto_add_atTop_iff_nat
      (f := fun n => reconstruction dom.curl_bijective (Z n T)) k] using
    tube.fixed_terminal
      (N := fun n => N (n+k)) (h := fun n => h (n+k)) (Z := fun n => Z (n+k))
      hY hφ hper hs hg₀ hx hb₀ hy ht' hfree (fun n => h₀ (n+k)) (fun n => hn (n+k))
      (ht.comp hh) (fun n => v (n+k)) a hβ (fun n => hstart (n+k)) he hi
      (fun n => (q (n+k)).flow) (hh.eventually hu) (Eventually.of_forall hp) hB

end SingleControl.Pulse.Cartesian
