module
public import SingleControl.CalibrationSampling
public import SingleControl.CalibrationAngle
public import SingleControl.MeshMatches
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The fixed-angle convergence theorem -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1650000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}
variable {a b t μ : ℝ} {w : Cone.Rough.V (interior A) T} {M N : Scalar (interior A) →L[ℝ] H (interior A)}
variable {m : ℕ → ℕ} {p : ∀ n, Fin (m n) → Slot}
  {Δ h : ℕ → ℝ} {F : ℕ → Load (interior A) T} {D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {L δ : ℝ} {E : Set Plane} {f : Frame L} {V : Plane → Plane}
  (g : ∀ n, Cut dom T (Δ n) γ (h n) β C (p n) l (F n) (D' n))
variable {hd : C ≤ D} {hs : ∀ n, D*h n ≤ 1} {hc : ∀ n, (g n).Control D}
  {R : ℝ}
variable {D₀ : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T} {G₀ : Load (interior A) T}
  {e : ℕ → Lp ℝ 2 (time T)} {X₀ : H (interior A)} {s : ℝ}
  {j : Lp (H (interior A)) 2 (time T)} {j' : ℕ → Lp (H (interior A)) 2 (time T)}
  {W : ℝ → H (interior A)}

theorem fixed_angle (tube : Tube f A E δ) (ha : 0 ≤ a) (hb : b ≤ T)
    (hM : ∀ u : Scalar (interior A), ⇑(M u) =ᵐ[volume.restrict (interior A)] fun x => u x • vector (V x))
    (hN : ∀ n, ∀ u : Scalar (interior A), ⇑(N u) =ᵐ[volume.restrict (interior A)] fun x => u x • (g n).V x)
    (he : Transported B (window a b μ M N))
    (hh : Tendsto h atTop (𝓝 0))
    (hn : ∀ n, a + m n * h n = b)
    (hj : ∀ n i, (p n i).stop ∈ Ioc (a+h n*i.val) (a+h n*i.val+h n))
    (hσ : ∀ n i, (∫ r in times (p n i).stop (p n i).r, (g n).σ i r) = μ*h n)
    (hp : ∀ n, Mesh.PriorValues (g n))
    {L₀ : ℝ} (hL : 0 ≤ L₀) (hR : 0 ≤ R)
    (hw : ∀ n, (Cut.grid (hc n) hd (hs n)).Controlled L₀ R)
    {U Z : ℕ → Set Plane} {P : ℕ → Plane → Plane} {Y : ℕ → ℝ}
    (st : ∀ n, Motion.Step (interior A) (U n) (Z n) (P n) (Y n))
    (hm : ∀ n i, Motion.Moves (U n) (Z n) (P n) ((g n).old i) ((g n).moved i))
    (hx : Expansion A h U P V)
    (hr : Receiving g G)

    (hs₀ : 0 < s) (hT : s < T) (hx₀ : X₀ ∈ Solenoidal (interior A))
    (hu : Tendsto (fun n => (g n).U 0) atTop (𝓝 X₀))
    (hF : Tendsto F atTop (𝓝 G₀))
    (hgap : ∀ n, DriftDistance (D' n) D₀ (e n)) (hₑ : Tendsto e atTop (𝓝 0))
    {C₀ : ℝ} (hB : Bounded D₀ C₀)
    (hz : Path l 1 X₀ w ((G₀ + G) + (D₀ + B) w) W)
    (hf : Tendsto j' atTop (𝓝 j))
    (hi : ∀ n, FinalBalance l s (j' n) (g n).jet (Cut.grid (hc n) hd (hs n)).U)
    (hz' : FinalBalance l s j w W) :
    Tendsto (fun n => Mesh.vorticity (interior A) (Cut.grid (hc n) hd (hs n)).U T)
      atTop (𝓝 (Mesh.vorticity (interior A) W T)) := by
  have hq := sampling g ha hb hh hn hj hσ hp hw
  have hJ := four_limits g tube ha hb hM hN he hd hh hs hc
    (fun n => (hw n).weights) (fun n => (hp n).estimate) st hm hx hr hq
  have h₀ : Tendsto (fun n => (Cut.grid (hc n) hd (hs n)).U 0) atTop (𝓝 X₀) :=
    hu.congr fun n => (without_zero (dom := dom) (Q := (g n).Q)
      (U := (g n).U) (g n).packed).symm
  exact Grid.terminal hs₀ hT hx₀ (fun n => Cut.grid (hc n) hd (hs n)) hL hR hw
    h₀ hF hgap hₑ hJ (drift_add (window_bound he) hB) ⟨W,hz⟩ hf hi hz'

end SingleControl.Calibration
