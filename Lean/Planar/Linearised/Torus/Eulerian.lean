module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Estimates
public import Planar.Linearised.Torus.TransportDerivativeEuler

/-! # The differential equation at every integer Sobolev order

The advection term is obtained by differentiating the pullback to
a fixed reference time. Its sign in the Eulerian equation is negative.
The source and the perturbation have the signs of (A.17).
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators
open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space)
open scoped ContDiff Topology
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
variable {w : Scalar} {g : C(Time S,Scalar)}
local notation "I" => Time S
set_option maxHeartbeats 900000

/-- The closed-interval derivative of the solution in Hᵐ. The order
m+1 trajectory on the right is the lift of the same physical solution. -/
theorem higher_derivative (m : ℕ) (hw : Regular m w) (hg : ContinuousHs m g)
    (hw' : Regular (m+1) w) (hg' : ContinuousHs (m+1) g) (s t : I) :
    HasDerivWithinAt (fun r => A.higher m hw hg (s,A.flow.transport.clip r))
      (hg.up t - (correction A.path m).op t (A.higher m hw hg (s,t)) -
        A.advection m t (A.higher (m+1) hw' hg' (s,t))) (Icc 0 S) t :=
  A.eulerian_derivative m (A.higher_mild m hw hg s) t _
    (A.higher_lower m (m+1) (Nat.le_succ m) hw hg hw' hg' s t).symm

/-- The strong L² equation. The last term is the first coordinate of
the Hᵐ representative of Y · ∇w. -/
theorem solution_derivative (m : ℕ) (hw : Regular m w) (hg : ContinuousHs m g)
    (hw' : Regular (m+1) w) (hg' : ContinuousHs (m+1) g) (s t : I) :
    HasDerivWithinAt (fun r => A.solution w g (s,A.flow.transport.clip r))
      (g t - (perturbation A.path).op t (A.solution w g (s,t)) -
        scalar m (A.advection m t (A.higher (m+1) hw' hg' (s,t)))) (Icc 0 S) t := by
  have hd := (scalar m).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ)
    (A.higher_derivative m hw hg hw' hg' s t)
  have hs (x y : Space m) : scalar m (x-y) = scalar m x - scalar m y := by
    exact (scalar m).toLinearMap.map_sub x y
  simp only [Function.comp_def,hs,correction_scalar,A.higher_scalar] at hd
  rw [show scalar m (hg.up t) = g t from (hg.1 t).scalar_up] at hd
  exact hd

private theorem forward_to_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : Kernel S E) (hT : T.Transport) (v : E) (s t : I) (y : E)
    (h : HasDerivWithinAt (fun r => T.op t (T.clip r) (T.op t s v)) y (Icc 0 S) t) :
    HasDerivWithinAt (fun r => T.op (T.clip r) s v) (-y) (Icc 0 S) t := by
  let N : Perturbation S E := {
    op := fun _ => 0
    strong := continuous_const
    bound := 0
    nonneg := le_rfl
    estimate := fun _ => norm_zero.le }
  have hw : T.Mild N v 0 s (fun a => T.op a s v) := by
    have hc : Continuous (fun a : I => ((a,s),v)) :=
      (continuous_id.prodMk continuous_const).prodMk continuous_const
    refine ⟨T.strong.comp hc,?_⟩
    intro a
    simp only [Kernel.carry,N,ContinuousMap.zero_apply,zero_apply,map_zero,
      intervalIntegral.integral_zero,add_zero,sub_zero]
  simpa only [N,ContinuousMap.zero_apply,zero_apply,sub_zero,zero_sub] using
    hw.eulerian_derivative hT t h

/-- Differentiation of T(t,s)f itself, with the spatial derivative
taken after transport. -/
theorem transport_derivative (m : ℕ) (v : Space (m+1)) (s t : I) :
    HasDerivWithinAt (fun r => (A.transport m).op (A.flow.transport.clip r) s
        (RealSobolevScale.lower m (m+1) (Nat.le_succ m) v))
      (-(A.advection m t ((A.transport (m+1)).op t s v))) (Icc 0 S) t := by
  refine forward_to_inverse (A.transport m) (A.transport_laws m) _ s t _ ?_
  rw [← A.transport_lower]
  have hd := A.forward_derivative m t t ((A.transport (m+1)).op t s v)
  have ht := (A.transport_laws m).diag t (A.advection m t ((A.transport (m+1)).op t s v))
  exact ht ▸ hd

end Planar.Linearised.Periodic.Operators
