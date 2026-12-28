module
public import SingleControl.InjectLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weak heat equation for the lift and its correction -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 140000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

variable {a b : ℝ → ℝ} {u : Plane → ℝ} (L : Lift Ω u)

theorem Lift.value_continuous (h : Amplitude S a b) : ContinuousOn (fun t => a t • L.q) (Icc 0 S) :=
  h.continuous.smul (continuousOn_const (c := L.q))

theorem Lift.grad_mem (h : Amplitude S a b) :
    MemLp (fun t => a t • L.D) 2 τ :=
  compact_mem (h.continuous.smul (continuousOn_const (c := L.D)))

theorem Lift.time_mem (h : Amplitude S a b) :
    MemLp (fun t => -(b t • L.V)) 2 τ :=
  compact_mem (h.slope.smul (continuousOn_const (c := L.V))).neg

theorem Lift.total_flux (h : Amplitude S a b) (p : HeatPath 1 S (0 : Scalar Ω) (L.force a b)) :
    WeakFlux S ((fun t => a t • L.q) + p.z)
      (fun t => (0 : H Ω) - (1:ℝ) • (((fun t => a t • L.D) + p.G) t)) := by
  have hj : MemLp (fun t => L.force a b t - (1:ℝ) • p.G t) 2 τ :=
    (L.mem h).sub (p.dissipation.const_smul (1:ℝ))
  refine (flux_add (L.flux h) p.equation (L.time_mem h) hj).congr_flux ?_
  exact Eventually.of_forall fun t => by
    simp only [Pi.add_apply,Lift.force,one_smul]
    abel

theorem zero_bound (Ω : Set Plane) (S : ℝ) :
    MemLp (0 : ℝ → Scalar Ω →L[ℝ] H Ω) 2 (volume.restrict (Icc (0:ℝ) S)) := by
  exact memLp_const (0 : Scalar Ω →L[ℝ] H Ω)

theorem Lift.solution (h : Amplitude S a b) (p : HeatPath 1 S (0 : Scalar Ω) (L.force a b)) :
    WallPath 1 S 0 ((fun t => a t • L.q)+p.z) ((fun t => a t • L.D)+p.G)
      (fun t x => a t * u x) := by
  refine ⟨(L.value_continuous h).add p.continuous,?_,(L.grad_mem h).add p.dissipation,
    Eventually.of_forall (fun _ => drift_zero Ω),zero_bound Ω S,?_⟩
  · filter_upwards [p.gradient] with t ht
    simp only [Pi.add_apply]
    exact trace_add (L.trace.smul (a t)) ht
  · simpa only [Pi.zero_apply,zero_apply] using L.total_flux h p

end SingleControl.Injection
