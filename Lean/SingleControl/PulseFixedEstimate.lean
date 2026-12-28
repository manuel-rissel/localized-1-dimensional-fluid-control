module

public import SingleControl.PulseFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Work identity and uniform estimate from a solution on one grid
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C : ℝ}

variable {A : Set Plane} {Δ : ℝ}


namespace FixedMesh
variable {dom : Domain (interior A) Γ} {Z : ℝ → (Scalar (interior A))} {l : VelocityInterpolation (interior A) K}
  {B : V (interior A) T →L[ℝ] Load (interior A) T} {F G : Load (interior A) T} {u : V (interior A) T}
  (q : FixedMesh dom T Δ γ h β C p Z l G u)

include q

theorem balance : JumpLaw T u (pulseRate (rhs l 1 u G) p q.slotFlux)
    (fun t => recover dom (Z t)) (ends p) q.increment := by
  have hs (w : (Scalar (interior A))) : recover dom w ∈ Solenoidal (interior A) :=
    val_mem (interior A) (reconstruction dom.curl_bijective w)
  refine pulse_jump_law q.packed q.dual q.square (Lp.memLp u) (fun _ _ => hs _)
    (fun _ => (Solenoidal (interior A)).sub_mem (hs _) (hs _)) (q.represents.mono (fun _ h => h.symm)) ?_
  intro z
  have he : recover dom (curl (interior A) z) = val (interior A) z := by
    change val (interior A) (reconstruction dom.curl_bijective (curl (interior A) z)) = _
    rw [reconstruction_curl]
  have h : jumpPair dom q.old q.moved q.incoming (curl (interior A) z) =
      (fun i => ⟪q.increment i,val (interior A) z⟫_ℝ) := by
    funext i
    rw [jumpPair,he]
    rfl
  rw [← h]
  exact q.equation z

theorem sample_energy (i : ι) : h*(1+q.S i)^2 ≤
    β*(h + ∫ r in History.pre (begins p) γ h i, ‖curl (interior A) (u r)‖^2) := by
  have hv := Finset.mem_univ i
  have hs : History.pre (begins p) γ h i ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc (q.schedule.first i hv) (q.schedule.started i hv))
  have he : (∫ r in History.pre (begins p) γ h i, ‖curl (interior A) (u r)‖^2) =
      ∫ r in History.pre (begins p) γ h i, ‖Z r‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs q.curl_rep] with r hr
    rw [hr]
  rw [he]
  exact q.sample i

theorem work_jump (i : ι) (m : ℝ) (hm : 0 ≤ m) (hu : ‖recover dom (Z (ends p i))‖ ≤ m) :
    max (jumpWork (ends p) q.increment (fun t => recover dom (Z t)) i) 0 ≤
      jumpFactor (interior A) C*(h*((1+q.S i)*m+(1+q.S i)+1+h*(1+q.S i)^2)) := by
  rw [q.outgoing] at hu
  rw [jumpWork,q.outgoing,increment,sub_sub_cancel]
  exact (q.packet i).outgoing q.schedule.step.le (q.nonneg i) hm
    (q.radius i) (q.contracted i) (q.displacement i) hu

omit q in
theorem kinetic (a : FixedMesh dom T Δ γ h β C p Z l (F+B u) u) :
    Kinetic γ h β C p a.S l B F u a.slotFlux (fun t => recover dom (Z t)) a.increment :=
  ⟨a.schedule,a.nn,a.nonneg,a.sample_energy,a.square,a.first,a.work_jump,a.balance⟩

end FixedMesh
end SingleControl.Pulse.Cartesian
