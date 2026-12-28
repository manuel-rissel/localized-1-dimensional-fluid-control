module
public import SingleControl.CalibrationCutBound
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The subtracted velocity equation on a signed train -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1600000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}

theorem Cut.rep (hv : ∀ᵐ t ∂time T, curl (interior A) (v t) = q.Z t) :
    ∀ᵐ t ∂time T, val (interior A) (v t) = recover dom (q.Z t) := by
  filter_upwards [hv] with t ht
  rw [← ht]
  change _ = val (interior A) (reconstruction dom.curl_bijective (curl (interior A) (v t)))
  rw [reconstruction_curl]

theorem Cut.balance (c : q.Control D) (hv : ∀ᵐ t ∂time T, curl (interior A) (v t) = q.Z t)
    (hD : ∃ L : ℝ, ∀ᵐ t ∂time T, ‖recover dom (q.Z t)‖ ≤ L) (z : X (interior A)) :
    CoefficientLaw T (fun t => ⟪without dom p q.Q q.U t,val (interior A) z⟫_ℝ)
      (fun t => rhs l 1 v (G+B v) t z)
      p q.R (testGradient z) (jumpPair dom q.old q.moved q.incoming (curl (interior A) z)) := by
  have hm : MemLp (rhs l 1 v (G+B v)) 2 (time T) := by
    obtain ⟨L,hL⟩ := hD
    apply MemLp.add _ (Lp.memLp (G+B v))
    apply velocityRHS_memLp l 1 (Lp.memLp v) MemLp.zero (E := L)
    filter_upwards [Cut.rep hv,hL] with t ht hb
    rwa [ht]
  exact subtract_pulses dom q.packed q.passive q.law (fun _ => rfl) (Cut.square c) z
    ((eval_memLp z hm).integrable (by norm_num))
    (signed_rate q.packed q.bounded q.nn q.full q.background q.transport q.split q.curl_ae
      hv q.trace (fun i => (c i).valid) l z)

end SingleControl.Calibration
