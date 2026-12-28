module
public import SingleControl.MeshSlot
import Mathlib.Tactic.Linarith

/-! # Independence from values outside a slot and uniqueness between jumps -/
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

theorem reads_eq_on (h : Reads dom Y x f α g z) (he : EqOn α β (Icc 0 T)) :
    Reads dom Y x f β g z := by
  obtain ⟨M,l,v,U,⟨ht,R,S,hm,hb,hp⟩,hz⟩ := h
  refine ⟨M,l,v,U,⟨ht,R,S,?_,hb,hp⟩,hz⟩
  filter_upwards [hm,ae_restrict_mem measurableSet_Icc] with t ht' ht''
  rwa [← he ht'']

theorem ReadsPart.unique (h : ReadsPart dom Y a b x f α g z)
    (h' : ReadsPart dom Y a b x f α g q) (hY : ProfileLift p Y)
    (hc : Continuous α) (hab : a ≤ b) : z = q := by
  obtain ⟨u,v,hu,hv,hr⟩ := h
  obtain ⟨u',v',hu',hv',hr'⟩ := h'
  have he : u = u' := Lp.ext (hu.trans hu'.symm)
  have he' : v = v' := Lp.ext (hv.trans hv'.symm)
  subst u' v'
  exact hr.unique hr' hY (hc.comp (continuous_const.add continuous_id)) (sub_nonneg.mpr hab)

def Grid (I : Set ℝ) (T : ℝ) : ℝ → List ℝ → Prop
  | a, [] => a < T
  | a, b :: ts => a < b ∧ b ∉ I ∧ Grid I T b ts

theorem Grid.lt (h : Grid I T a ts) : a < T := by
  induction ts generalizing a with
  | nil => exact h
  | cons b ts ih =>
    rw [Grid] at h
    exact h.1.trans (ih h.2.2)

end SingleControl.Mesh
