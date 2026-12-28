module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Particles
public import Planar.Linearised.Torus.Velocity
public import Planar.Linearised.Material

/-! # Transport, vorticity and velocity for a general periodic path

All three operators refer to the same motion. The flow takes the final
time first, while the continuous solution on the time square takes
the initial time first.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators
open Set MeasureTheory ControlFoundations.Registry
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
set_option maxHeartbeats 900000

def particle (s : I) (x : Plane) (t : ℝ) := A.aux.B (Clock.inv S t) (clock S s) x

theorem particle_initial (s : I) (x : Plane) : A.particle s x s = x :=
  A.aux.identity _ _

theorem particle_ode (s : I) (x : Plane) (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (A.particle s x) (lift (Y t) (A.particle s x t)) (Icc 0 S) t :=
  A.trajectory ⟨t,ht⟩ s x

theorem particle_determined (s : I) (x : Plane) (z : ℝ → Plane) (hi : z s = x)
    (hz : ∀ t ∈ Icc 0 S, HasDerivWithinAt z (lift (Y t) (z t)) (Icc 0 S) t) :
    EqOn z (A.particle s x) (Icc 0 S) :=
  particle_unique A.path s hz (A.particle_ode s x) (hi.trans (A.particle_initial s x).symm)

theorem jacobian (s t : I) (x : Plane) :
    (fderiv ℝ (fun y => A.particle s y t) x).det = 1 :=
  A.aux.jacobian _ _ x

theorem lift_flow (t s : I) (x : Plane) :
    A.flow.Φ t s (toTorus x) = toTorus (A.particle s x t) := A.agrees _ _ _

theorem transport_ae (t s : I) (w : Scalar) :
    ⇑(A.flow.transport.op t s w) =ᵐ[haar] ⇑w ∘ A.flow.Φ s t := A.flow.formula t s w

theorem isometry (t s : I) (w : Scalar) :
    ‖A.flow.transport.op t s w‖ = ‖w‖ := A.flow.isometry t s w

def solution (w : Scalar) (g : C(I,Scalar)) : C(I × I,Scalar) :=
  A.flow.transport.run (perturbation A.path) w g

theorem equation_A_17 (w : Scalar) (g : C(I,Scalar)) (s : I) :
    A.flow.transport.Mild (perturbation A.path) w g s (fun t => A.solution w g (s,t)) :=
  A.flow.transport.equation_A_17 _ w g s

theorem existsUnique_mild (w : Scalar) (g : C(I,Scalar)) (s : I) :
    ∃! v, A.flow.transport.Mild (perturbation A.path) w g s v :=
  ⟨_,A.equation_A_17 w g s,fun _ h => h.unique (A.equation_A_17 w g s)⟩

theorem linearized_source_estimate (w : Scalar) (g : C(I,Scalar)) (s t : I) (hst : s ≤ t) :
    period * ‖A.solution w g (s,t)‖ ≤ Real.exp ((perturbation A.path).bound * S) *
      (period * ‖w‖ + ∫ r in (s:ℝ)..(t:ℝ), period * ‖g (A.flow.transport.clip r)‖) := by
  have he := A.flow.transport.linearized_source_estimate (perturbation A.path) w g s t hst
  rw [show A.flow.transport.bound = 1 from rfl, one_mul, mul_one] at he
  rw [intervalIntegral.integral_const_mul, ← mul_add, mul_left_comm _ period]
  exact mul_le_mul_of_nonneg_left he period_pos.le

theorem restart (w : Scalar) (g : C(I,Scalar)) (s r t : I) :
    A.solution (A.solution w g (s,r)) g (r,t) = A.solution w g (s,t) :=
  Kernel.run_restart A.flow.laws (perturbation A.path) w g s r t

theorem inverse (w : Scalar) (s t : I) :
    A.solution (A.solution w 0 (s,t)) 0 (t,s) = w :=
  Kernel.run_inverse A.flow.laws (perturbation A.path) w s t

theorem conservation (w : Scalar) (s t : I) :
    (∫ q, A.solution w 0 (s,t) q ∂haar) = ∫ q, w q ∂haar :=
  preserved_integral A.flow A.path w s t

theorem fixed (c : ℝ) (s t : I) :
    A.solution (Lp.const 2 haar c) 0 (s,t) = Lp.const 2 haar c :=
  preserved_constant A.flow A.path c s t

def velocity : Kernel S H1.State := H1.propagator A.flow A.path

theorem velocity_laws : A.velocity.Transport := H1.laws A.flow A.path

theorem velocity_curl (t s : I) (u : H1.State) :
    H1.curl (A.velocity.op t s u) = A.solution (H1.curl u) 0 (s,t) :=
  H1.scalarKernel_apply A.flow A.path t s (H1.curl u)

theorem velocity_inverse (t s : I) (u : H1.State) :
    A.velocity.op s t (A.velocity.op t s u) = u := H1.inverse A.flow A.path t s u

theorem velocity_duhamel (u : H1.State) (G : C(I,H1.State)) (s t : I) :
    H1.solution A.flow A.path u G (s,t) = A.velocity.op t s u +
      ∫ r in (s:ℝ)..(t:ℝ), A.velocity.op t (A.flow.transport.clip r)
        (G (A.flow.transport.clip r)) :=
  H1.duhamel A.flow A.path u G s t

theorem physical_duhamel (u : H1.State) (G : C(I,H1.State)) (s t : I) :
    Planar.Extras.TorusCurl.K (encode (A.solution (H1.curl u) (H1.source G) (s,t))) =
      H1.field (A.velocity.op t s u) + ∫ r in (s:ℝ)..(t:ℝ),
        H1.field (A.velocity.op t (A.flow.transport.clip r) (G (A.flow.transport.clip r))) :=
  H1.physical_duhamel A.flow A.path u G s t

end Planar.Linearised.Periodic.Operators
