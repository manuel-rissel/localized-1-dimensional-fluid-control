module
public import SingleControl.MeshEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Restart the initial physical solution from a positive time -/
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

theorem LocalPath.after_zero
    (h : LocalPath dom Y 0 b x f α g U)
    (hY : ProfileLift p Y) (hc : Continuous α) (hs : 0 ≤ s)
    (hz : U s = (recover dom z).val) :
    LocalPath dom Y s b (recover dom z) f α g U := by
  obtain ⟨f',g',hf,hg,K',l',v,hv⟩ := h
  have he : s+(b-s) ≤ b-0 := by rw [add_sub_cancel,sub_zero]
  obtain ⟨f'',hf'⟩ := shift_Lp hs he f'
  obtain ⟨g'',hg'⟩ := shift_Lp hs he g'
  have hα : Continuous (fun t => α (s+t)) := hc.comp (continuous_const.add continuous_id)
  obtain ⟨_,_,hb⟩ := hY.velocity dom hα (b-s)
  have hz' : (fun t => α (s+t) • Y) =ᵐ[time (b-s)] fun t => α (0+(s+t)) • Y :=
    Eventually.of_forall fun t => by simp only [zero_add]
  refine (hv.shift dom.isOpen hs he hb hz' hf' (shift_arc dom hs he hg')).elim fun v' hv' => ?_
  refine ⟨f'',g'',hf'.trans ?_,hg'.trans ?_,K',l',v',?_⟩
  · simpa only [zero_add,Filter.EventuallyEq] using shift_ae hs he hf
  · simpa only [zero_add,Filter.EventuallyEq] using shift_ae hs he hg
  simpa only [zero_add,hz] using hv'.2

end SingleControl.Mesh
