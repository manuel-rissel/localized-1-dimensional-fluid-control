module
public import SingleControl.CalibrationTested
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Identifying the effective drift and vorticity trace in the nonlinear limit -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1400000

variable {Ω Γ : Set Plane} {T t K C M : ℝ} {l : VelocityInterpolation Ω K}
  {B B' : V Ω T →L[ℝ] Load Ω T} {d : Lp ℝ 2 (time T)}

variable {x y : H Ω} {u : V Ω T} {U : ℝ → H Ω} {F : Load Ω T}
  {J : ℝ → X Ω → ℝ}

variable {x' : ℕ → H Ω} {F' : ℕ → Load Ω T} {D : ℕ → V Ω T →L[ℝ] Load Ω T}
  {e : ℕ → Lp ℝ 2 (time T)} {u : ℕ → V Ω T} {U : ℕ → ℝ → H Ω}
  {J : ℕ → ℝ → X Ω → ℝ}

def WeakGraph (u : ℕ → V Ω T) (w : V Ω T) : Prop :=
  ∀ L : V Ω T →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L w))

/-- The time integral of the packet terms is tested against a fixed
energy vector. The effective drift acts on the weak graph limit. -/
def PrefixLimit (u : ℕ → V Ω T) (J : ℕ → ℝ → X Ω → ℝ)
    (G : Load Ω T) (E : V Ω T →L[ℝ] Load Ω T) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ w : V Ω T, WeakGraph (u ∘ φ) w →
    ∀ t ∈ Icc 0 T, ∀ z, Tendsto (fun n => J (φ n) t z) atTop
      (𝓝 (∫ r in (0:ℝ)..t, (G + E w) r z))

structure SequenceBounds (u : ℕ → V Ω T) (U : ℕ → ℝ → H Ω) (C M : ℝ) : Prop where
  nn : 0 ≤ C
  curls : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M
  velocity : ∀ n, ∀ t ∈ Icc 0 T, ‖U n t‖ ≤ C
  agrees : ∀ n, ∀ᵐ t ∂time T, val Ω (u n t) = U n t
  variation : ∀ z : X Ω, ∃ R ≥ 0, ∀ n,
    Variation T R (fun t => ⟪U n t,val Ω z⟫_ℝ)

theorem SequenceBounds.ae (b : SequenceBounds u U C M) (n : ℕ) :
    ∀ᵐ t ∂time T, ‖val Ω (u n t)‖ ≤ C := by
  filter_upwards [b.agrees n,ae_restrict_mem measurableSet_Icc] with t ht h
  rw [ht]
  exact b.velocity n t h

theorem pass_to_limit (dom : Domain Ω Γ) (m : DirichletModes Ω) (hT : 0 ≤ T) (hx : x ∈ Solenoidal Ω)
    {G : Load Ω T} {E : V Ω T →L[ℝ] Load Ω T}
    (b : SequenceBounds u U C M)
    (ht : ∀ n, Tested l (x' n) (u n) (U n) (F' n + D n (u n)) (J n))
    (hx' : Tendsto x' atTop (𝓝 x)) (hf : Tendsto F' atTop (𝓝 F))
    (hd : ∀ n, DriftDistance (D n) B (e n)) (he : Tendsto e atTop (𝓝 0))
    {w : V Ω T} (hg : WeakGraph u w)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 (time T) (u n)) atTop
        (𝓝 ((val Ω).compLpL 2 (time T) w)))
    (hi : ∀ t ∈ Icc 0 T, ∀ z, Tendsto (fun n => J n t z) atTop
      (𝓝 (∫ r in (0:ℝ)..t, (G + E w) r z))) :
    Solves l 1 x (B+E) (F+G) w := by
  have hJ (i : m.ι) (t : ℝ) (h : t ∈ Icc 0 T) :=
    excess_limit dom (u := u) (D := D) (J := J) hx' hd he b.curls hi h (dom.modeJet m i)
  have hL (L : Load Ω T →L[ℝ] ℝ) : Tendsto (fun n => L (F' n+B (u n))) atTop
      (𝓝 (L (F+B w))) := by
    simp only [map_add]
    exact ((L.continuous.tendsto F).comp hf).add (hg (L.comp B))
  have hw := passage dom m l 1 hT hx u w (fun n => F' n+B (u n))
    (F+B w) (G+E w) (fun n => b.ae n) (fun n => b.curls n) hv hg hL
    (fun n i t => excess x (x' n) (D n (u n) - B (u n)) (J n) t (dom.modeJet m i))
    hJ (fun n => (ht n).modes dom m
      (extra_sum (F' n) (B (u n)) (D n (u n))) (b.agrees n) (b.ae n))
  change ∃ U, Path l 1 x w (F+G+(B w + E w)) U
  rw [add_add_add_comm F G (B w) (E w)]
  exact hw

end SingleControl.Calibration
