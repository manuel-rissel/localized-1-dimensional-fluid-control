module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.VelocitySpace
public import Planar.Linearised.Duhamel

/-! # The periodic velocity propagator in V₀¹

Lift the scalar propagator by the physical curl isomorphism. This step
uses only the flow's continuity, area preservation and composition laws.
The specific trajectories are supplied separately.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.H1

open Set MeasureTheory Filter ControlFoundations.Registry
open Planar.Extras.TorusCurl
open scoped Topology
set_option maxHeartbeats 300000

variable {S : ℝ} {Y : ℝ → C(Torus, Plane)}
variable (F : Flow S haar) (h : SmoothPath S Y)
local notation "I" => Time S

def scalarKernel : Kernel S Scalar := F.transport.evolution (perturbation h)

theorem scalarKernel_laws : (scalarKernel F h).Transport :=
  F.transport.evolution_laws (perturbation h) F.laws

theorem scalarKernel_apply (t s : I) (w : Scalar) :
    (scalarKernel F h).op t s w = F.transport.run (perturbation h) w 0 (s,t) :=
  F.transport.evolution_apply (perturbation h) t s w

theorem scalarKernel_average (t s : I) (w : Scalar) :
    average ((scalarKernel F h).op t s w) = average w := by
  rw [scalarKernel_apply,average_eq,average_eq,preserved_integral]

def pair : Scalar →L[ℝ] L2 × Scalar := (K.comp encode).prod (ContinuousLinearMap.id ℝ _)

theorem pair_mem (t s : I) (u : State) :
    pair ((scalarKernel F h).op t s (curl u)) ∈ space := by
  apply (mem_iff _).mpr
  exact ⟨rfl,(scalarKernel_average F h t s _).trans (average_curl u)⟩

def liftOp (t s : I) : State →L[ℝ] State :=
  (pair.comp (((scalarKernel F h).op t s).comp curl)).codRestrict space (pair_mem F h t s)

/-- Final time first, as in U_Y(t,s). -/
def propagator : Kernel S State where
  time := F.time
  op := liftOp F h
  strong := (pair.continuous.comp ((scalarKernel F h).strong.comp
    (continuous_fst.prodMk (curl.continuous.comp continuous_snd)))).subtype_mk
      (fun p => pair_mem F h p.1.1 p.1.2 p.2)
  bound := ‖pair‖ * (scalarKernel F h).bound * ‖curl‖
  nonneg := mul_nonneg (mul_nonneg (norm_nonneg pair) (scalarKernel F h).nonneg) (norm_nonneg curl)
  estimate t s := by
    apply ContinuousLinearMap.opNorm_le_bound (liftOp F h t s)
      (mul_nonneg (mul_nonneg (norm_nonneg pair) (scalarKernel F h).nonneg) (norm_nonneg curl))
    intro u
    change ‖pair ((scalarKernel F h).op t s (curl u))‖ ≤ _
    simp only [mul_assoc]
    refine (pair.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg pair))
    exact (((scalarKernel F h).op t s).le_opNorm _).trans
      (mul_le_mul ((scalarKernel F h).estimate t s) (curl.le_opNorm u)
        (norm_nonneg _) (scalarKernel F h).nonneg)

theorem curl_propagator (t s : I) (u : State) :
    curl ((propagator F h).op t s u) = (scalarKernel F h).op t s (curl u) := rfl

theorem field_propagator (t s : I) (u : State) :
    field ((propagator F h).op t s u) =
      K (encode (F.transport.run (perturbation h) (curl u) 0 (s,t))) := by
  rw [field_eq,curl_propagator,scalarKernel_apply]

theorem laws : (propagator F h).Transport where
  diag t u := curl_injective ((scalarKernel_laws F h).diag t (curl u))
  comp t r s u := curl_injective ((scalarKernel_laws F h).comp t r s (curl u))

theorem cocycle (t r s : I) (u : State) :
    (propagator F h).op t r ((propagator F h).op r s u) = (propagator F h).op t s u :=
  (laws F h).comp t r s u

theorem inverse (t s : I) (u : State) :
    (propagator F h).op s t ((propagator F h).op t s u) = u :=
  (cocycle F h s t s u).trans ((laws F h).diag s u)

/-- A uniform physical H¹ estimate over the whole time square. -/
theorem bounded (t s : I) (u : State) :
    hsNorm 1 (field ((propagator F h).op t s u)) ≤
      2 * (propagator F h).bound * hsNorm 1 (field u) := by
  let U := propagator F h
  have hp := period_pos
  have hb := U.nonneg
  calc
    _ ≤ 2 * period * ‖U.op t s u‖ := (norm_equivalence _).2
    _ ≤ 2 * period * (U.bound * ‖u‖) := mul_le_mul_of_nonneg_left
      (((U.op t s).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (U.estimate t s) (norm_nonneg _))) (by positivity)
    _ = 2 * U.bound * (period * ‖u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_equivalence u).1 (by positivity)

private theorem continuous_at_data {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Kernel S E) (x : E) : Continuous (fun p : I × I => V.op p.1 p.2 x) :=
  V.strong.comp (continuous_id.prodMk (continuous_const (y := x)))

theorem strong (u : State) :
    Continuous (fun p : I × I => (propagator F h).op p.1 p.2 u) :=
  continuous_at_data (propagator F h) u

/-- Convergence of the actual velocity differences in the prescribed
Sobolev norm, including at the diagonal. -/
theorem physical_strong (u : State) (p : I × I) :
    Tendsto (fun q : I × I =>
      hsNorm 1 (field ((propagator F h).op q.1 q.2 u) - field ((propagator F h).op p.1 p.2 u)))
      (𝓝 p) (𝓝 0) := by
  let v := fun r : I × I => (propagator F h).op r.1 r.2 u
  have hc : Continuous v := strong F h u
  have hl : Tendsto (fun q => 2 * period * ‖v q - v p‖) (𝓝 p) (𝓝 0) := by
    have hh : Continuous (fun q => 2 * period * ‖v q - v p‖) :=
      continuous_const.mul (hc.sub (continuous_const (y := v p))).norm
    simpa only [sub_self, norm_zero, mul_zero] using hh.tendsto p
  simp_rw [← map_sub]
  exact squeeze_zero (fun _ => hs_nonneg _) (fun _ => (norm_equivalence _).2) hl

end Planar.Linearised.Periodic.H1
