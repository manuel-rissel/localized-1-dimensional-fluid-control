module
public import SingleControl.SignedPassiveHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Wall pairing and homogeneous graph after subtracting the signed packet -/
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


variable (d : Heater a b ρ) (h : Domain (interior A) Γ)

theorem heat_trace (hr : 0 < ρ) (ht : t ∈ Flux.times e ρ) :
    TracePair (heatQ h d e t) (heatD h d e t) (gamma b e ρ t • pairing h a.q) := by
  intro w
  have ha := poisson_pair h (d.p.poisson _ (elapsed_mem ht)).graph w
  have hb := (smooth_green h a.smooth a.vanishes a.datum).pair h w
  rw [real_inner_comm,real_inner_comm (curl (interior A) w)] at ha
  rw [heatQ,heatD,Lifted.state,Lifted.gradState,map_add,map_smul,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,gamma_shift hr,Pi.smul_apply,smul_eq_mul,Cone.Passive.pairing]
  linarith [congrArg (gamma b e ρ t * ·) hb]

theorem heat_graph (hr : 0 < ρ) (ht : t ∈ Flux.times e ρ) :
    DirichletGraph (heatQ h d e t - gamma b e ρ t • read h a.smooth.continuous)
      (heatD h d e t - gamma b e ρ t • read h (smooth_gradient a.smooth).continuous) := by
  rw [heatQ,heatD,Lifted.state,Lifted.gradState,gamma_shift hr,
    add_sub_cancel_right,add_sub_cancel_right]
  exact (d.p.poisson _ (elapsed_mem ht)).graph

theorem heat_start (hs : tsupport b ⊆ Ioo 0 1) (e : ℝ) :
    heatQ h d e (e-ρ^2) = 0 ∧ heatD h d e (e-ρ^2) = 0 := by
  rw [heatQ,heatD,sub_self]
  refine ⟨d.state_zero h a.smooth (prep_off hs ρ).eq_of_nhds,?_⟩
  rw [Lifted.gradState,(d.p.flat_G 0).base.2,(prep_off hs ρ).eq_of_nhds,Pi.zero_apply,zero_smul,add_zero]

end SingleControl.Signed
