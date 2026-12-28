module

public import SingleControl.PulseOrdinaryTerminal
public import SingleControl.PulseFixedTail

/-!
# Terminal convergence with local sample and packet estimates

A fixed-grid solution on each mesh suffices. The velocity bound,
integrated dissipation and weighted slot sums are consequences.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 3200000

variable {L δ x y T Δ C K γ β B₀ : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {N : ℕ → ℕ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)} {l : VelocityInterpolation (interior A) K}
  {X₀ : H (interior A)} {F : Load (interior A) T}
  {b : ℝ} {body : Lp (H (interior A)) 2 (time T)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}

theorem Tube.fixed_terminal (tube : Tube f A E δ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y d φ δ) (hg₀ : ∀ j, Continuous (d.rate j))
    (hx : 0 ≤ x) (hb₀ : 0 < b) (hy : y < b) (ht' : b < T)
    (hfree : ∀ w, BodyOnly b (F+B w) body)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (v : ℕ → V (interior A) T)
    (q : ∀ n, FixedMesh dom T Δ γ (h n) β C (d.slots (n := N n) x (h n) (h₀ n)) (Z n)
      l (F+B (v n)) (v n))
    (hβ : 0 ≤ β) (hstart : ∀ n, recover dom (Z n 0) = X₀)
    (hW : ∀ n, (q n).W = (q 0).W) (hid : ∀ n, (q n).moved = (q n).old)
    (u : ∀ n, Fin (N n) × Fin m → Flow)
    (hu : ∀ᶠ n in atTop, ∀ a, ForSlot f A Y (φ a.2) (d.slots x (h n) (h₀ n) a) (u n a))
    (hP : ∀ᶠ n in atTop, ∀ a, ⇑((q n).incoming a) =ᵐ[volume.restrict (interior A)]
      u n a (ListData.ending x (h n) a))
    (hB : Bounded B B₀) :
    ∃ (D : Fin m → Scalar (interior A) →L[ℝ] ℝ) (G : Load (interior A) T)
        (w : V (interior A) T) (W : ℝ → H (interior A)) (z : X (interior A)),
      (∀ j, WallFunctional tube Y d φ j (D j)) ∧ Effective d D x y G ∧
      Path l 1 X₀ w (F+G+B w) W ∧ val (interior A) z = W T ∧
      Tendsto (fun n => reconstruction dom.curl_bijective (Z n T)) atTop (𝓝 z) := by
  have hT := hb₀.le.trans ht'.le
  obtain ⟨k,D,a,he,hw,hi,ha,hv,hc⟩ :=
    FixedMesh.tail hT h₀ ht v q hβ hstart hW hid hB
  have hh := tendsto_add_atTop_nat k
  have hp : ∀ᶠ n in atTop, ∀ i, ⇑((a n).incoming i) =ᵐ[volume.restrict (interior A)]
      u (n+k) i (ListData.ending x (h (n+k)) i) := by
    filter_upwards [hh.eventually hP] with n hn
    rw [ha n]
    exact hn
  have hinit : X₀ ∈ Solenoidal (interior A) := by
    rw [← hstart 0]
    exact val_mem _ (reconstruction dom.curl_bijective _)
  simpa only [tendsto_add_atTop_iff_nat
      (f := fun n => reconstruction dom.curl_bijective (Z n T)) k] using
    tube.ordinary_terminal
      (N := fun n => N (n+k)) (h := fun n => h (n+k)) (Z := fun n => Z (n+k))
      hY hφ hper hs hg₀ hx hb₀ hy ht' hfree (fun n => h₀ (n+k)) (fun n => hn (n+k))
      (ht.comp hh) a hv hw hi (fun n => u (n+k)) (hh.eventually hu) hp
      (fun n => v (n+k)) he hinit hB hc

end SingleControl.Pulse.Cartesian
