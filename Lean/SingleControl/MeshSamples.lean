module
public import SingleControl.MeshKinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Vorticity at the right-hand limits -/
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

def vorticity (Ω : Set Plane) (U : ℝ → H Ω) (t : ℝ) :=
  curl Ω (strongValue Ω (U t))

theorem vorticity_eq (dom : Domain Ω Γ) (e : U s = val Ω (u s)) :
    vorticity Ω U s = curl Ω (u s) :=
  congrArg (curl Ω) (val_injective dom.isOpen ((val_strongValue ⟨u s,e.symm⟩).trans e))

theorem vorticity_recovered (dom : Domain Ω Γ) (e : U s = (recover dom q).val) :
    vorticity Ω U s = q := by
  have hw : val Ω (reconstruction dom.curl_bijective q) = U s := e.symm
  have hi : strongValue Ω (U s) = reconstruction dom.curl_bijective q :=
    val_injective dom.isOpen ((val_strongValue ⟨_,hw⟩).trans hw.symm)
  rw [vorticity,hi,curl_reconstruction]

theorem vorticity_ae {j : Fin n → H Ω} {D : ℝ → X Ω →L[ℝ] ℝ}
    (dom : Domain Ω Γ) (h : JumpLaw T u D U τ j) :
    vorticity Ω U =ᵐ[time T] fun t => curl Ω (u t) :=
  h.agrees.mono (fun _ he => vorticity_eq dom he)

theorem Before.sample {r : Fin n → Scalar Ω} {i : Fin n}
    (h : Before dom Y a x f α g Q τ r U i) :
    vorticity Ω U (τ i) = Q (r i) :=
  vorticity_recovered dom h.1

end SingleControl.Mesh
