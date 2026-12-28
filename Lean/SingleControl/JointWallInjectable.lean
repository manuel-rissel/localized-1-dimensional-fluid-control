module
public import SingleControl.JointWallAvailable

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Converting one available trace to the physical injection -/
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


variable {J : Set ℝ} {L : Type} [TopologicalSpace L] {B : L → ℝ → ℝ}


theorem Available.injectable {p : ℝ → ℝ} (h : Available dom c Y φ p)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ)
    (hψ : Continuous ψ) (ho : OnWall c ψ) (hp : p =ᵐ[Cone.Inlet.ds c] ψ ∘ c.ξ) :
    Injectable dom c Y φ ψ := by
  intro T a d η ε ha hd ht hη he K L _ _ _ _ _ _ X F D hs hJ hj
  obtain ⟨J,hJ,hj',hD⟩ := hJ
  obtain ⟨f,hf⟩ := joint_drive ha.le hd.le ht F
  have hc : Continuous (fun i : L × ℝ => D i.1 i.2) := by
    simpa only [iteratedDeriv_zero] using hj 0
  have hv : Continuous (fun i : (L × ℝ) × Plane => D i.1.1 i.1.2 * ψ i.2) :=
    (hc.comp continuous_fst).mul (hψ.comp continuous_snd)
  obtain ⟨G,hG,hg⟩ := arc_signals c d hv
  let W : C(L,Signals c d) := ⟨G,hG⟩
  have hw : ∀ y, JointTrace c (ψ ∘ c.ξ) (D y) (W y) := hg
  let R := (recover dom).comp X
  have hw' (y : L) : ∀ᵐ t ∂time d, ⇑(W y t) =ᵐ[Cone.Inlet.ds c] fun r =>
      (0 : ℝ → ℝ) t * φ r + D y t * p r := by
    filter_upwards [hw y] with t ht
    filter_upwards [ht,hp] with r h₁ h₂
    rw [h₁,h₂,Pi.zero_apply,zero_mul,zero_add]
  obtain ⟨B,⟨I,hB⟩,hz,hc',hb⟩ := h d η ε hd hη he K L R f (fun _ => 0) D ∅ J
    (silent_background L d) (background hs hJ hj' hD hj) W hw'
  have hb' : Family L d 0 η B := valid_family hB
    (fun y => by simpa [Pulse.primitive] using hz y)
    (fun y t => by simpa [Pulse.primitive] using hc' y t)
  obtain ⟨S,hS,Z,hZ⟩ := actual_response dom hY hφ hd hB R f F hf
  refine ⟨_,delayed_family ha.le hd hb',Z,fun k y => ⟨(hZ k y).2,?_⟩⟩
  intro z G' h'
  exact hb k y _ (hS y) _ _ (hZ k y).1 (injection_read ho (hw y) h' (hf k) Y)

end SingleControl.JointWall
