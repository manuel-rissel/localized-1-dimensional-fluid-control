module
public import SingleControl.JointWallQuick

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Signed autonomous flows suffice for all Hamiltonian motions -/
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


local notation "μ" => volume.restrict Ω
variable {ψ : Plane → ℝ} {f g : Plane → Plane} {J : Update Ω}


theorem pull_id : (Grid.pull (MeasurePreserving.id μ) : Scalar Ω → Scalar Ω) = id := by
  funext v
  exact Lp.ext (Lp.coeFn_compMeasurePreserving v (MeasurePreserving.id μ))

theorem pull_comp (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ) :
    (Grid.pull (hf.comp hg) : Scalar Ω → Scalar Ω) = (Grid.pull hg) ∘ (Grid.pull hf) := by
  funext v
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving v (hf.comp hg)).trans
    ((Lp.coeFn_compMeasurePreserving (Grid.pull hf v) hg).trans
      (hg.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v hf))).symm

theorem pull_contraction (hf : MeasurePreserving f μ μ) (x y : Scalar Ω) :
    ‖Grid.pull hf x-Grid.pull hf y‖ ≤ ‖x-y‖ := by
  rw [← map_sub]
  exact (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ f hf).norm_map _ |>.le

/-- Only one autonomous, compactly supported stream function at a time.
The two signs are covered by the arbitrary real flow time. -/
def Elementary (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ) : Prop :=
  ∀ (ψ : Plane → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hi : tsupport ψ ⊆ Ω)
    (g : Extension.Flow (closure Ω) ψ) (t : ℝ),
      Quick dom c Y φ (Grid.pull ((Hamilton.Allowed.flow hs hc hi g t).area dom))

theorem Elementary.allowed (h : Elementary dom c Y φ) (hf : Hamilton.Allowed Ω f) :
    Quick dom c Y φ (Grid.pull (hf.area dom)) := by
  induction hf with
  | identity =>
    rw [show (Hamilton.Allowed.identity (Ω := Ω)).area dom = MeasurePreserving.id μ from
      Subsingleton.elim _ _,pull_id]
    exact quick_id _ _ _ _
  | flow hs hc hi g t => exact h _ hs hc hi g t
  | comp hf hg ihf ihg =>
    rw [show (Hamilton.Allowed.comp hf hg).area dom = (hf.area dom).comp (hg.area dom) from
      Subsingleton.elim _ _,pull_comp (hf.area dom) (hg.area dom)]
    exact ihg.comp ihf (pull_contraction (hg.area dom))

theorem Elementary.motion (h : Elementary dom c Y φ)
    (hj : J ∈ motions dom (Hamilton.motions Ω)) :
    ∃ R, Quick dom c Y φ R ∧ ∀ x, J x = recover dom (R x) := by
  obtain ⟨f,hf,hf',rfl⟩ := hj
  change Hamilton.Allowed Ω f at hf
  obtain ⟨g,hg,hl,_⟩ := hf.inverse
  refine ⟨_,h.allowed hg,fun x => ?_⟩
  exact congrArg (recover dom)
    (Grid.inverse_action hf' (hg.area dom) (Eventually.of_forall hl) x)

end SingleControl.JointWall
