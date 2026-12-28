module

public import SingleControl.PulseFlowRate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global pulse balance from the physical equation
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ K C M : ℝ} {dom : Domain (interior A) Γ}
  {W : ℝ → (Scalar (interior A))} {Q : ι → ℝ → (Scalar (interior A))} {V : (H (interior A))} {Y : ℝ → (H (interior A))}
  {F D P : ℝ → (H (interior A))} {L : ι → ℝ → (H (interior A))}
  {g : ℝ → X (interior A) → ℝ} {G : Load (interior A) T}

/-- The momentum balance for the full vorticity W. D denotes its
gradient, P the advective flux and F the force. L lists the passive
packet gradients. -/
structure PhysicalBalance (dom : Domain (interior A) Γ) (T : ℝ) (p : ι → Slot) (W : ℝ → (Scalar (interior A)))
    (Q : ι → ℝ → (Scalar (interior A))) (Y : ℝ → (H (interior A))) (V : (H (interior A)))
    (F D P : ℝ → (H (interior A))) (L : ι → ℝ → (H (interior A))) : Prop where
  continuity : ContinuousOn W (Icc 0 T)
  physical : ∀ᵐ t ∂time T, Flux.Advects dom (W t) (Y t) V (train p t) (P t)
  square : MemLp (fun t => P t - D t + turnField (interior A) (F t)) 2 (time T)
  equation : WeakFlux T W (fun t => P t - D t + turnField (interior A) (F t))
  passive : ∀ i, PassiveFlux (p i) (Q i) (Flux.passive (p i) (Q i) V - L i)

theorem PhysicalBalance.removed (a : PhysicalBalance dom T p W Q Y V F D P L)
    (hp : Packed T Δ p)
    (hc : 0 ≤ M) (hy : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖Y t x‖ ≤ M)
    (hV : ∀ᵐ x ∂volume.restrict (interior A), ‖V x‖ ≤ M)
    (htrace : ∀ᵐ t ∂time T, TracePair (remainder p Q W t) (D t-pulseField p L t) (g t))
    (hl : ∀ᵐ t ∂time T, LinearLoad (remainder p Q W t) (F t) (Y t) (g t) (G t))
    (l : VelocityInterpolation (interior A) K) (u : SingleControl.Cone.Rough.V (interior A) T)
    (hu : ∀ᵐ t ∂time T, val (interior A) (u t) = recover dom (remainder p Q W t))
    (hdual : MemLp (rhs l 1 u G) 2 (time T))
    (hv : ∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r),
      Flux.Valid dom (Q i t) (remainder p Q W t) (Y t))
    (hr : SquareField p (fun i => Flux.total dom (p i) (Q i) (remainder p Q W) Y V))
    (old : ι → (Scalar (interior A))) (z : X (interior A)) :
    CoefficientLaw T (fun t => ⟪recover dom (remainder p Q W t),val (interior A) z⟫_ℝ)
      (fun t => rhs l 1 u G t z) p
      (fun i => Flux.total dom (p i) (Q i) (remainder p Q W) Y V)
      (testGradient z) (jumpPair dom old old (fun i => Q i (ends p i)) (curl (interior A) z)) := by
  refine removed_law dom hp a.passive a.equation a.square hr old z
    ((eval_memLp z hdual).integrable (by norm_num)) ?_
  filter_upwards [hy,hu,Flux.split_train hp hV hc a.physical hv,htrace,hl] with t h₁ h₂ h₃ h₄ h₅
  apply flow_rate l u G hc h₁ h₂ h₃ h₄ h₅ _ z
  rw [pulseField_sub p (fun i => Flux.passive (p i) (Q i) V) L]
  abel

end SingleControl.Pulse.Cartesian
