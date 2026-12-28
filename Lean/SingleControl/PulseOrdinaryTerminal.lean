module

public import SingleControl.PulseNonlinearLimit
public import SingleControl.PulseTerminalIdentification

/-!
# Terminal convergence of ordinary auxiliary trains

The mesh ends before a common positive free interval. The terminal
velocity therefore converges in the graph norm to the value of the
effective nonlinear path. A common body force is allowed on that interval.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 3200000

variable {L δ x y T Δ C K M B₀ : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {N : ℕ → ℕ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)} {l : VelocityInterpolation (interior A) K}
  {X₀ : H (interior A)} {F : Load (interior A) T}
  {b : ℝ} {body : Lp (H (interior A)) 2 (time T)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}

theorem Tube.ordinary_terminal (tube : Tube f A E δ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y d φ δ) (hg : ∀ j, Continuous (d.rate j))
    (hx : 0 ≤ x) (hb₀ : 0 < b) (hy : y < b) (ht' : b < T)
    (hfree : ∀ w, BodyOnly b (F+B w) body)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (q : ∀ n, Auxiliary dom T Δ (h n) C (d.slots (n := N n) x (h n) (h₀ n)) (Z n))
    (hvel : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hW : ∀ n, (q n).W = (q 0).W) (hid : ∀ n, (q n).moved = (q n).old)
    (u : ∀ n, Fin (N n) × Fin m → Flow)
    (hu : ∀ᶠ n in atTop, ∀ a, ForSlot f A Y (φ a.2) (d.slots x (h n) (h₀ n) a) (u n a))
    (hP : ∀ᶠ n in atTop, ∀ a, ⇑((q n).incoming a) =ᵐ[volume.restrict (interior A)]
      u n a (ListData.ending x (h n) a))
    (v : ℕ → V (interior A) T) (eq : ∀ n, (q n).Equation l X₀ (v n) (F+B (v n)))
    (hinit : X₀ ∈ Solenoidal (interior A)) (hB : Bounded B B₀)
    (hb : ∀ n, ‖(curl (interior A)).compLpL 2 (time T) (v n)‖ ≤ M) :
    ∃ (D : Fin m → Scalar (interior A) →L[ℝ] ℝ) (G : Load (interior A) T)
        (w : V (interior A) T) (W : ℝ → H (interior A)) (z : X (interior A)),
      (∀ j, WallFunctional tube Y d φ j (D j)) ∧ Effective d D x y G ∧
      Path l 1 X₀ w (F+G+B w) W ∧ val (interior A) z = W T ∧
      Tendsto (fun n => reconstruction dom.curl_bijective (Z n T)) atTop (𝓝 z) := by
  have hT := hb₀.le.trans ht'.le
  have hlim := tube.nonlinear_limit hY hφ hper hs hg hx hT
    h₀ hn ht q hvel hW hid u hu hP v eq hinit hB hb
  refine hlim.elim fun D hD => ?_
  refine hD.elim fun G hG => ?_
  refine hG.elim fun w hsol => ?_
  refine Exists.elim hsol.2.2.1 fun W hw => ?_
  have hend (n : ℕ) (i : Fin (N n) × Fin m) :
      (d.slots x (h n) (h₀ n) i).stop ≤ b := by
    obtain ⟨i,j⟩ := i
    exact ((ListData.interval_subset (h₀ n) (hn n).le i
      (ListData.end_mem x (h₀ n) i j)).2).trans hy.le
  refine (Auxiliary.terminal q v eq hvel hb₀ ht' hy hend hfree
    hsol.2.1 hw hsol.2.2.2.1).elim fun z hz => ?_
  exact ⟨D,G,w,W,z,hsol.1,hsol.2.1,hw,hz⟩

end SingleControl.Pulse.Cartesian
