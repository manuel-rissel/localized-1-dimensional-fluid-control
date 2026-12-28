module
public import SingleControl.MeshInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Recovering an interval law from the effective response -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

def LocalPath (dom : Domain Ω Γ) (Y : H Ω) (a b : ℝ)
    (x : Solenoidal Ω) (f : Drive Ω T) (α : ℝ → ℝ)
    (g : Signals c T) (U : ℝ → H Ω) : Prop :=
  ∃ (f' : Drive Ω (b-a)) (g' : Signals c (b-a)),
    (⇑f' =ᵐ[time (b-a)] fun t => f (a+t)) ∧
    (⇑g' =ᵐ[time (b-a)] fun t => g (a+t)) ∧
    ∃ (K : ℝ) (l : VelocityInterpolation Ω K) (v : V Ω (b-a)),
      Solution l 1 x.val (fun t => α (a+t) • Y) f' (wallSignal dom c (b-a) g') v
        (fun t => U (a+t))

theorem ReadsPart.interval (h : ReadsPart dom Y a b x f α g q)
    (hY : ProfileLift p Y) (l : VelocityInterpolation Ω R)
    (hm : Multiplies T (fun t => α t • Y) M) (hc : Continuous α)
    (ha : 0 ≤ a) (ht : b ≤ T) :
    ∃ u U, IntervalLaw l (wallLoad dom 1 f g) M a b u U x.val (recover dom q).val ∧
      LocalPath dom Y a b x f α g U := by
  obtain ⟨f',g',hf,hg,_,_,v,U,hv,hu⟩ := h
  have he : a+(b-a) ≤ T := by rwa [add_sub_cancel]
  have hl : Multiplies (b-a) (fun t => α (a+t) • Y) (fun t => M (a+t)) := shift_ae ha he hm
  obtain ⟨_,_,hw⟩ := hY.velocity dom (hc.comp (continuous_const.add continuous_id)) (b-a)
  obtain ⟨B,hB⟩ := hl.transport hw dom.isOpen
  have hp := (JointWall.switch hv l).path hl hB
  have hs : ⇑(wallLoad dom 1 f' g') =ᵐ[time (b-a)] fun t => wallLoad dom 1 f g (a+t) :=
    shift_source ha he hf (shift_arc dom ha he hg) 1
  refine ⟨_,_,from_path hp hu ((rate_ae l (wallLoad dom 1 f' g') hB v).trans
    (rate_shift hs l M v)),f',g',hf,hg,_,l,v,?_⟩
  simpa only [add_sub_cancel_left] using JointWall.switch hv l

end SingleControl.Mesh
