module
public import SingleControl.TimeJoint
import Mathlib.Tactic.Linarith

/-! # Removing the free margins in the uniform endpoint topology -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

def startMargin (hd : 0 < d) : Margin d := ⟨0,le_rfl,by linarith⟩

theorem copies_of_margins (hd : 0 < d) (V : C(Margin d × K,Scalar Ω))
    (hi : ∀ k, G a d (F k) (X k) (V (startMargin hd,k)))
    (hc : ∀ r : Margin d, 0 < r.val → ∀ ε > 0, ∃ Z,
      Takes dom c Y φ a (a+d) w e F X Z ∧ ∀ k, ‖Z k-V (r,k)‖ < ε) :
    ∃ Z : C(K,Scalar Ω), (∀ k, G a d (F k) (X k) (Z k)) ∧
      Z ∈ closure {W | Takes dom c Y φ a (a+d) w e F X W} := by
  refine ⟨V.curry (startMargin hd),hi,Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (V.curry.continuous.continuousAt (x := startMargin hd)) _ (half_pos hε)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hδ (by linarith : 0 < d/4))
  let r : Margin d := ⟨x,hx.le,(lt_min_iff.mp hx').2.le⟩
  have hd' : dist r (startMargin hd) < δ := by
    change dist x (0:ℝ) < δ
    rw [Real.dist_eq,sub_zero,abs_of_pos hx]
    exact (lt_min_iff.mp hx').1
  obtain ⟨Z,hZ,h'⟩ := hc r hx _ (half_pos hε)
  refine ⟨Z,hZ,?_⟩
  have hh : dist Z (V.curry r) ≤ ε/2 := (ContinuousMap.dist_le (half_pos hε).le).mpr
    (fun k => by rw [dist_eq_norm]; exact (h' k).le)
  rw [dist_comm]
  exact (dist_triangle _ (V.curry r) _).trans_lt ((add_lt_add_of_le_of_lt hh
    (h hd')).trans_eq (add_halves _))

end SingleControl.Reversal
