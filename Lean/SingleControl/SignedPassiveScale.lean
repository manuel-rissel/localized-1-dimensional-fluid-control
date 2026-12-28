module
public import SingleControl.SignedPassiveBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A signed scalar multiple of one positive preparation -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}


variable {s : Slot} {d : ℝ}

theorem SlotPath.scaled_flow (q : SlotPath dom a b ρ e) (d : ℝ) :
    ClassicalFlow A (-a.Y) b e ρ (d • q.W) := by
  have h := q.classical
  refine ⟨h.cont.const_smul d,?_,?_,?_,?_⟩
  · intro x hx
    simp only [Pi.smul_apply,h.init x hx,smul_zero]
  · exact fun t ht x hx => (h.first t ht x hx).const_smul d
  · intro t ht x hx
    rw [Pi.smul_apply,fderiv_const_smul_field]
    exact (h.second t ht x hx).const_smul d
  intro t ht x hx
  refine ((h.pde t ht x hx).const_smul d).congr_deriv ?_
  simp only [Pi.smul_apply,laplace,Hess,fderiv_const_smul_field]
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ (q.W t)) d]
  simp only [Pi.smul_apply,smul_apply,smul_eq_mul]
  ring

theorem SlotPath.scaled_trace (q : SlotPath dom a b ρ e) (d : ℝ) (ht : t ∈ Flux.times e ρ) :
    TracePair ((d • q.Q) t) ((d • q.D) t)
      ((d • gamma b e ρ) t • Cone.Passive.pairing dom a.q) := by
  intro w
  have he := congrArg (d * ·) (q.trace t ht w)
  simp only [Pi.smul_apply,smul_eq_mul] at he
  rw [Pi.smul_apply,Pi.smul_apply,map_smul,real_inner_smul_right,real_inner_smul_right,
    ← mul_add,he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem graph_scale {z : Scalar Ω} {G : H Ω} (h : DirichletGraph z G) (d : ℝ) :
    DirichletGraph (d • z) (d • G) := by
  obtain ⟨P,hP,hG⟩ := h
  refine ⟨fun n => d • P n,hP.const_smul d,?_⟩
  simpa only [map_smul] using hG.const_smul d

theorem SlotPath.scaled_graph (q : SlotPath dom a b ρ e) (d : ℝ) :
    ∀ᵐ t ∂volume.restrict (Flux.times e ρ),
      DirichletGraph ((d • q.Q) t - (d • gamma b e ρ) t • a.value dom)
        ((d • q.D) t - (d • gamma b e ρ) t • a.diff dom) := by
  filter_upwards [q.graph_ae] with t ht
  simpa only [Pi.smul_apply,smul_sub,smul_smul,smul_eq_mul] using graph_scale ht d

end SingleControl.Signed
