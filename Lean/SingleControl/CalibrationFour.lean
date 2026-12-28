module
public import SingleControl.CalibrationSamples
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Combining the four prefix limits -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 2200000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}
variable {a b t μ : ℝ} {w : Cone.Rough.V (interior A) T} {M N : Scalar (interior A) →L[ℝ] H (interior A)}
variable {I : ℕ → Type} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {Δ h : ℕ → ℝ} {F : ℕ → Load (interior A) T} {D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {L δ : ℝ} {E : Set Plane} {f : Frame L} {V : Plane → Plane}
  (g : ∀ n, Cut dom T (Δ n) γ (h n) β C (p n) l (F n) (D' n))

private theorem combine {a b c d e f : ℕ → ℝ} {x y z : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) (hc : Tendsto c atTop (𝓝 z))
    (hd : Tendsto (fun n => d n + b n) atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ n, f n = a n + d n - c n - e n) :
    Tendsto f atTop (𝓝 (x+(-y-z))) := by
  have hm : Tendsto d atTop (𝓝 (-y)) := by
    simpa only [zero_sub,add_sub_cancel_right] using (hd.sub hb)
  have hh := ((ha.add hm).sub hc).sub he
  rw [sub_zero,add_sub_assoc] at hh
  exact hh.congr (fun n => (hf n).symm)

theorem four_limits (tube : Tube f A E δ) (ha : 0 ≤ a) (hb : b ≤ T)
    (hM : ∀ u : Scalar (interior A), ⇑(M u) =ᵐ[volume.restrict (interior A)] fun x => u x • vector (V x))
    (hN : ∀ n, ∀ u : Scalar (interior A), ⇑(N u) =ᵐ[volume.restrict (interior A)] fun x => u x • (g n).V x)
    (he : Transported B (window a b μ M N))
    (hd : C ≤ D) (hh : Tendsto h atTop (𝓝 0)) (hs : ∀ n, D*h n ≤ 1)
    (hc : ∀ n, (g n).Control D)
    {R : ℝ} (hw : ∀ n, Weights (h n) R R (p n) (g n).S)
    (ho : ∀ n i, ‖(g n).old i‖ ≤ (g n).S i)
    {U Z : ℕ → Set Plane} {P : ℕ → Plane → Plane} {Y : ℕ → ℝ}
    (st : ∀ n, Motion.Step (interior A) (U n) (Z n) (P n) (Y n))
    (hm : ∀ n i, Motion.Moves (U n) (Z n) (P n) ((g n).old i) ((g n).moved i))
    (hx : Expansion A h U P V)
    (hr : Receiving g G) (hq : Sampling g a b μ) :
    PrefixLimit (fun n => (g n).jet) (fun n => (Cut.grid (hc n) hd (hs n)).impulse) G B := by
  intro φ hφ w hwm t ht z
  have h₀ := defect_limit tube dom hM (g 0).nn hw ho (fun n => (g n).displacement)
    st hm hx t (curl (interior A) z)
  have h₁ := hq φ hφ w hwm t ht
  let d := derivative dom N (curl (interior A) z)
  have h₂ : Tendsto (fun n => (g (φ n)).driftPrefix t z) atTop (𝓝 (μ * integrated a b t w d)) :=
    (h₁ d).2.congr (fun n => ((g (φ n)).test_drift (hN (φ n)) t z).symm)
  have h₃ := combine
    (d := fun n => shifted dom (p (φ n)) (g (φ n)).old (g (φ n)).moved t (curl (interior A) z))
    (f := fun n => (Cut.grid (hc (φ n)) hd (hs (φ n))).impulse t z)
    ((hr t ht z).comp hφ) (h₁ (derivative dom M (curl (interior A) z))).1 h₂
    (h₀.comp hφ) ((extra_limit g hh hd hc hw t z).comp hφ)
    (fun n => Cut.impulse (hc (φ n)) hd (hs (φ n)) t z)
  have target := (sum_prefix (F := G) (G := B w) ht z).trans
    (congrArg ((∫ r in (0:ℝ)..t, G r z) + ·) (window_limit dom ha hb ht he w z))
  exact h₃.mono_right (le_of_eq (congrArg nhds target.symm))

end SingleControl.Calibration
