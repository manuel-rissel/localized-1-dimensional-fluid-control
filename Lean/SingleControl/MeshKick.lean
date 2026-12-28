module
public import SingleControl.MeshTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Composition of two instantaneous motions on a common control clock -/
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
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

variable {R : Scalar Ω →L[ℝ] Scalar Ω} {v l : ℝ}

theorem Kick.comp (h : Kick dom c Y φ Q w e) (h' : Kick dom c Y φ R v l) :
    Kick dom c Y φ (R.comp Q) (w+v) (e+l) := by
  intro a d T η ε ha hd ht hη hε K _ _ _ X F
  obtain ⟨δ,hδ,hR⟩ := Metric.uniformContinuous_iff.mp R.uniformContinuous (ε/2)
    (half_pos hε)
  obtain ⟨r,hr,α,hα,V,hV⟩ := h ha hd ht (half_pos hη) hδ X F
  obtain ⟨s,hs,β,hβ,Z,hZ⟩ := h' (add_nonneg ha hr.1.le) (sub_pos.mpr hr.2)
    (show a+r+(d-r) ≤ T by linarith) (half_pos hη) (half_pos hε) V F
  have har : a ≤ a+r := le_add_of_nonneg_right hr.1.le
  have has : a+r ≤ a+r+s := le_add_of_nonneg_right hs.1.le
  refine ⟨r+s,⟨add_pos hr.1 hs.1,by linarith [hs.2]⟩,α+β,?_,Z,?_⟩
  · rw [← add_assoc, show e+l+η = e+η/2+(l+η/2) by ring]
    exact hα.add hβ ha har has
  intro k
  constructor
  · rw [← add_assoc]
    exact Acts.join hα hβ har has (hV k).1 (hZ k).1
  have h₁ := hR (show dist (V k) (Q (X k)) < δ by rw [dist_eq_norm]; exact (hV k).2)
  rw [dist_eq_norm] at h₁
  have hh := dist_triangle (Z k) (R (V k)) (R (Q (X k)))
  simp only [dist_eq_norm] at hh
  rw [ContinuousLinearMap.comp_apply]
  linarith [(hZ k).2]

end SingleControl.Mesh
