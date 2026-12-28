module
public import SingleControl.CalibrationUniform
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulseUniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Uniform bounds and the cumulative equation along a grid sequence -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 750000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

namespace Grid
variable {dom : Domain Ω Γ} {Z : ℝ → (Scalar Ω)} {l : VelocityInterpolation Ω K}
  {G : Load Ω T} {u : V Ω T}
  (q : Grid dom T Δ γ h β C p Z l G u)



variable {I : ℕ → Type} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {Δ h : ℕ → ℝ} {Z : ℕ → ℝ → Scalar Ω} {G : ℕ → Load Ω T} {u : ℕ → V Ω T}
  (g : ∀ n, Grid dom T (Δ n) γ (h n) β C (p n) (Z n) l (G n) (u n))

theorem sequence {L N : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hc : ∀ n, (g n).Controlled L N) :
    SequenceBounds u (fun n => (g n).U) L L := by
  refine ⟨hL,fun n => (hc n).curl,fun n => (hc n).energy,fun n => (g n).agrees,?_⟩
  intro z
  refine ⟨cost dom C N (curl Ω z),cost_nonneg dom (g 0).nn hN _,fun n => ?_⟩
  have he : recover dom (curl Ω z) = val Ω z := by
    change val Ω (reconstruction dom.curl_bijective (curl Ω z)) = _
    rw [reconstruction_curl]
  have hv := (hc n).variation (curl Ω z)
  rwa [he] at hv

variable {B : V Ω T →L[ℝ] Load Ω T} {F G : Load Ω T}
  {E : V Ω T →L[ℝ] Load Ω T}
  {D : ℕ → V Ω T →L[ℝ] Load Ω T} {F' : ℕ → Load Ω T}
  {e : ℕ → Lp ℝ 2 (time T)} {x : H Ω} {w : V Ω T}

theorem terminal {L N s : ℝ} (hs : 0 < s) (hT : s < T) (hx : x ∈ Solenoidal Ω)
    (g : ∀ n, Grid dom T (Δ n) γ (h n) β C (p n) (Z n) l (F' n + D n (u n)) (u n))
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hc : ∀ n, (g n).Controlled L N)
    (hx' : Tendsto (fun n => (g n).U 0) atTop (𝓝 x))
    (hf : Tendsto F' atTop (𝓝 F))
    (hd : ∀ n, DriftDistance (D n) B (e n)) (he : Tendsto e atTop (𝓝 0))
    (hj : PrefixLimit u (fun n => (g n).impulse) G E)
    {R : ℝ} (hb : Bounded (B+E) R) (hw : Solves l 1 x (B+E) (F+G) w)
    {W : ℝ → H Ω} {f : Lp (H Ω) 2 (time T)} {f' : ℕ → Lp (H Ω) 2 (time T)}
    (hF : Tendsto f' atTop (𝓝 f))
    (a : ∀ n, FinalBalance l s (f' n) (u n) ((g n).U))
    (z : FinalBalance l s f w W) :
    Tendsto (fun n => curl Ω (strongValue Ω ((g n).U T))) atTop (𝓝 (curl Ω (strongValue Ω (W T)))) := by
  have hu := terminal_convergence dom hs hT hx (D := D) (J := fun n => (g n).impulse)
    (sequence g hL hN hc) (fun n => (g n).tested) hx' hf hd he hj hb hw hF a z
  exact hu

end Grid

end SingleControl.Calibration
