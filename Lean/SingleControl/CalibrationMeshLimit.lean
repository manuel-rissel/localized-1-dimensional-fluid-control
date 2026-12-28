module
public import SingleControl.CalibrationMeasured
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The fixed-angle limit with moving data -/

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

variable {X : ℕ → Solenoidal (interior A)} {J : ℕ → Reset.Drive (interior A) T} {U R : ℕ → Lp ℝ 2 (time T)}
  {B' D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T} {e' : ℕ → Wall L}
  {M' : ℕ → Scalar (interior A) →L[ℝ] H (interior A)} {μ' : ℕ → ℝ} {α' : ℕ → ℝ → ℝ}

open SingleControl.Pulse.Cartesian.Flux
variable {m : ℕ} {p : Fin m → Slot} {h γ κ Δ C₀ C₁ C₂ R₁ R₂ : ℝ}
  {V F : Plane → Plane} {S Z : Set Plane}
  {v z₀ : Scalar (interior A)} {α₀ : ℝ → ℝ}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}

variable {m : ℕ → ℕ} {p : ∀ n, Fin (m n) → Slot} {h : ℕ → ℝ}
  {b' : ℕ → ℝ → ℝ} {v z₀ : ℕ → Scalar (interior A)}
  {Q : ℕ → Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {S Z : ℕ → Set Plane} {P : ℕ → Plane → Plane} {H' : ℕ → ℝ}

theorem answer_mesh (q : Answer tube dom l s x j y z u r B D e)
    (d : ∀ n, Measured dom l s γ κ C₀ C₁ C₂ R₁ R₂ (h n) μ (p n) (X n) (J n) y Y
      (U n) (α' n) (b' n) (B' n) (Q n) (v n) (z₀ n))
    (hs : 0 < s) (hT : s < T) (ha : 0 ≤ a) (hb : b ≤ T)
    (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀)
    (hB : Channel Y α u B C) (hr : ⇑r =ᵐ[time T] (Ioc a b).indicator β)
    (hM : ∀ u : Scalar (interior A), ⇑(M u) =ᵐ[volume.restrict (interior A)] fun x => u x • vector (V x))
    (hN : ∀ u : Scalar (interior A), ⇑(N u) =ᵐ[volume.restrict (interior A)] fun x => u x • Y x)
    (he : Transported D (window a b μ M N))
    (hh : Tendsto h atTop (𝓝 0))
    (hn : ∀ n, a + m n * h n = b)
    (ht : ∀ n i, (p n i).stop ∈ Ioc (a+h n*i.val) (a+h n*i.val+h n))
    (hl : 0 ≤ R₁) (hl' : 0 ≤ R₂)
    (st : ∀ n, Motion.Step (interior A) (S n) (Z n) (P n) (H' n))
    (hm : ∀ n w, Motion.Moves (S n) (Z n) (P n) w (Q n w))
    (hx : Expansion A h S P V)
    (hi : ∀ w τ, Tendsto (fun n => ∑ i, if (p n i).stop ≤ τ then
        ⟪recover dom (b' n ((p n i).stop) • v n),recover dom w⟫_ℝ else 0) atTop
      (𝓝 (∫ t in Ioc a b ∩ Iic τ, β t *
        (functional dom z w + wallLoad tube dom e w))))
    (hx₀ : Tendsto (fun n => (X n).val) atTop (𝓝 x.val)) (hj : Tendsto J atTop (𝓝 j))
    (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto z₀ atTop (𝓝 q.endValue) := by
  have hg : ⇑(scaled z r) =ᵐ[time T] (Ioc a b).indicator (fun t => β t • z) := by
    filter_upwards [scaled_eq z r,hr] with t ht he'
    rw [ht,he']
    by_cases h : t ∈ Ioc a b <;> simp [h]
  have hz := frozen_receiving (fun n => (d n).cut) tube e β hr hg ha (fun n => (d n).pulse) hi
  have hn' (n : ℕ) (v : Scalar (interior A)) :
      ⇑(N v) =ᵐ[volume.restrict (interior A)] fun x => v x • (d n).cut.V x := by
    rw [(d n).velocity]
    exact hN v
  have hm' (n : ℕ) i : Motion.Moves (S n) (Z n) (P n) ((d n).cut.old i) ((d n).cut.moved i) := by
    rw [(d n).moved]
    exact hm n _
  exact (fixed_angle (fun n => (d n).cut) (hc := fun n => (d n).control)
    (hd := (d 0).le) (hs := fun n => (d n).small)
    tube ha hb hM hn' he hh hn ht (fun n => (d n).mass) (fun n => (d n).prior)
    hl hl' (fun n => (d n).bounded) st hm' hx hz hs hT x.property
    (hx₀.congr fun n => (d n).start.symm) (force_limit dom hj (scaled_limit y hu))
    (fun n => (d n).channel.distance hB hy) (channel_zero hu H₀) hB.bound
    q.path hj (fun n => (d n).final) q.final).congr fun n => (d n).value

end SingleControl.Calibration
