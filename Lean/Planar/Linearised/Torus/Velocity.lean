module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.VelocityKernel
public import Planar.Linearised.Torus.Evolution

/-! # Velocity reconstruction and variation of constants on the physical torus

For continuous V₀¹ sources, reconstruct the velocity from the unique scalar
solution of (A.17). The Duhamel identity holds in the complete graph space
and after projection to the actual vector fields. The conclusions here
are for the integral equation.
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

def source (G : C(I,State)) : C(I,Scalar) :=
  ⟨fun r => curl (G r),curl.continuous.comp G.continuous⟩

theorem run_average (u : State) (G : C(I,State)) (s t : I) :
    average (F.transport.run (perturbation h) (curl u) (source G) (s,t)) = 0 := by
  let V := scalarKernel F h
  have hi := (V.carry_continuous t (source G).continuous).intervalIntegrable (μ := volume) s t
  have ha (r : ℝ) : average (V.carry t (source G) r) = 0 :=
    (scalarKernel_average F h t (V.clip r) _).trans (average_curl _)
  rw [Kernel.duhamel,map_add]
  change average (V.op t s (curl u)) + average (∫ r in (s:ℝ)..(t:ℝ), V.carry t (source G) r) = 0
  rw [← average.intervalIntegral_comp_comm hi,
    (scalarKernel_average F h t s _).trans (average_curl u)]
  simp only [ha,intervalIntegral.integral_zero,zero_add]

/-- Reconstruction from the forced scalar solution. Arguments are ordered
as in Kernel.run, namely the initial time followed by the final time. -/
def solution (u : State) (G : C(I,State)) : C(I × I,State) :=
  let w := F.transport.run (perturbation h) (curl u) (source G)
  let hw : ∀ p : I × I, pair (w p) ∈ space := fun p =>
    (mem_iff _).mpr ⟨rfl,run_average F h u G p.1 p.2⟩
  ⟨fun p => ⟨pair (w p), hw p⟩,(pair.continuous.comp w.continuous).subtype_mk hw⟩

theorem curl_solution (u : State) (G : C(I,State)) (s t : I) :
    curl (solution F h u G (s,t)) =
      F.transport.run (perturbation h) (curl u) (source G) (s,t) := rfl

theorem field_solution (u : State) (G : C(I,State)) (s t : I) :
    field (solution F h u G (s,t)) =
      K (encode (F.transport.run (perturbation h) (curl u) (source G) (s,t))) :=
  field_eq _

theorem solution_mild (u : State) (G : C(I,State)) (s : I) :
    F.transport.Mild (perturbation h) (curl u) (source G) s
      (fun t => curl (solution F h u G (s,t))) :=
  F.transport.equation_A_17 _ _ _ _

theorem existsUnique_velocity (u : State) (G : C(I,State)) (s : I) :
    ∃! v : I → State, Continuous v ∧
      F.transport.Mild (perturbation h) (curl u) (source G) s (curl ∘ v) := by
  refine ⟨fun t => solution F h u G (s,t),
    ⟨(solution F h u G).continuous.comp (continuous_const.prodMk continuous_id),
      solution_mild F h u G s⟩,?_⟩
  intro v hv
  funext t
  exact curl_injective (congrFun (hv.2.unique (solution_mild F h u G s)) t)

theorem initial (u : State) (G : C(I,State)) (s : I) : solution F h u G (s,s) = u :=
  curl_injective ((solution_mild F h u G s).initial F.laws)

theorem restart (u : State) (G : C(I,State)) (s r t : I) :
    solution F h (solution F h u G (s,r)) G (r,t) = solution F h u G (s,t) := by
  apply curl_injective
  rw [curl_solution,curl_solution,curl_solution,Kernel.run_restart F.laws]

theorem duhamel (u : State) (G : C(I,State)) (s t : I) :
    solution F h u G (s,t) = (propagator F h).op t s u +
      ∫ r in (s:ℝ)..(t:ℝ), (propagator F h).carry t G r := by
  apply curl_injective
  have hi := ((propagator F h).carry_continuous t G.continuous).intervalIntegrable
    (μ := volume) s t
  rw [curl_solution,map_add,curl_propagator,← curl.intervalIntegral_comp_comm hi,Kernel.duhamel]
  rfl

theorem physical_duhamel (u : State) (G : C(I,State)) (s t : I) :
    K (encode (F.transport.run (perturbation h) (curl u) (source G) (s,t))) =
      field ((propagator F h).op t s u) +
        ∫ r in (s:ℝ)..(t:ℝ), field ((propagator F h).op t (F.transport.clip r)
          (G (F.transport.clip r))) := by
  have hi := ((propagator F h).carry_continuous t G.continuous).intervalIntegrable
    (μ := volume) s t
  rw [← field_solution,duhamel,map_add,← field.intervalIntegral_comp_comm hi]
  rfl

end Planar.Linearised.Periodic.H1

namespace Planar.Linearised.Periodic.Profile

open Set MeasureTheory ControlFoundations.Registry
open H1

variable {S : ℝ} (P : Profile S)
local notation "I" => Time S

/-- The velocity propagator for Y(t) = a(t) Z, with the actual flow proved
in Profile. No trajectories or area identities are additional data. -/
def velocity : Kernel S State := propagator P.flow P.path

theorem velocity_laws : P.velocity.Transport := laws P.flow P.path

theorem velocity_inverse (t s : I) (u : State) :
    P.velocity.op s t (P.velocity.op t s u) = u := H1.inverse P.flow P.path t s u

theorem velocity_curl (t s : I) (u : State) :
    curl (P.velocity.op t s u) = P.evolution (curl u) 0 (s,t) :=
  scalarKernel_apply P.flow P.path t s (curl u)

theorem velocity_duhamel (u : State) (G : C(I,State)) (s t : I) :
    solution P.flow P.path u G (s,t) = P.velocity.op t s u +
      ∫ r in (s:ℝ)..(t:ℝ), P.velocity.op t (P.flow.transport.clip r)
        (G (P.flow.transport.clip r)) :=
  duhamel P.flow P.path u G s t

end Planar.Linearised.Periodic.Profile
