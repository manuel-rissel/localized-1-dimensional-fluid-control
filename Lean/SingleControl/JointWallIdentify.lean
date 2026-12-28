module
public import SingleControl.JointWallResponse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Identifying the strong injection and coupled physical endpoints -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


theorem Reads.acts (h : Reads dom Y x f α g q)
    (hY : ProfileLift m Y) (hc : Continuous α) (hd : 0 < d)
    (hg : JointTrace c φ α g) (hf : ⇑f =ᵐ[time d] fun t => F (a+t))
    (he : ∀ t, β (a+t) = α t) : Acts dom c Y φ a (a+d) F β x q := by
  intro U hU hx
  obtain ⟨M,l,f',g',v,hf',hg',hv⟩ := hU a d le_rfl hd le_rfl
  have hf' : f' = f := Lp.ext (hf'.trans hf.symm)
  have he' : (fun t => β (a+t)) = α := funext he
  rw [he'] at hg'
  have hg' : g' = g := same_trace hg' hg
  simp only [he,hf',hg',hx] at hv
  exact h.determines hY hc hd.le hv

theorem injection_read (ho : OnWall c ψ) (hg : JointTrace c (ψ ∘ c.ξ) α g)
    (h : Vorticity dom d q F (fun t x => α t * ψ x) z' G) (hf : ⇑f =ᵐ[time d] F)
    (Y : H Ω) : Reads dom Y (recover dom q) f 0 g (z' d) := by
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  have hz : Velocity d 0 (0 : ℝ → H Ω) := by
    refine ⟨continuous_const.aestronglyMeasurable,?_⟩
    refine Eventually.of_forall fun _ => ?_
    filter_upwards [Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx
    rw [Pi.zero_apply,hx,Pi.zero_apply,norm_zero]
  obtain ⟨w,_,hw⟩ := (injection_flux ho hg h).rough l hf hz
  have hi : recovered dom z' 0 = (recover dom q).val := by
    rw [recovered,h.initial]
    rfl
  rw [hi] at hw
  refine ⟨M,l,w,recovered dom z',?_,rfl⟩
  rw [show (fun t => (0 : ℝ → ℝ) t • Y) = (0 : ℝ → H Ω) by
    funext t; exact zero_smul _ _]
  exact hw

end SingleControl.JointWall
