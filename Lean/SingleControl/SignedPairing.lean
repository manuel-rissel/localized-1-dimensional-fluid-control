module
public import SingleControl.SignedCutOperator

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The adjoint action of the physical impulse on arbitrary tests -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open scoped InnerProductSpace
variable {F : Plane → Plane}

theorem Transports.embedding (h : Transports u F C) : MeasurableEmbedding F := by
  let e : Plane ≃ᵐ Plane :=
    ⟨⟨F,u.back,h.left,h.right⟩,h.cont.measurable,u.area.measurable⟩
  exact e.measurableEmbedding

theorem Transports.pair (h : Transports u F C) (ho : IsOpen Ω)
    (z : Scalar Ω) (g : Plane → ℝ) :
    (∫ x in Ω, u.operator ho z x * g x) = ∫ x in C, z x * g (F x) := by
  let q := fun x => z (u.back x) * g x
  have ha : (∫ x in Ω, u.operator ho z x * g x) =
      ∫ x in Ω, u.active.indicator q x := by
    apply integral_congr_ae
    filter_upwards [u.act_ae ho z] with x hx
    change u.act ho z x * g x = _
    rw [hx]
    by_cases hn : x ∈ u.active <;> simp [Cut.Passage.apply,hn,q]
  have hb := h.area.setIntegral_preimage_emb h.embedding q u.active
  have he : F ⁻¹' u.active = C := Set.ext h.survives
  rw [he] at hb
  rw [ha,integral_indicator u.meas,Measure.restrict_restrict_of_subset h.inside,← hb]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (fun y => z y * g (F x)) (h.left x)

theorem Transports.inner (h : Transports u F C) (ho : IsOpen Ω) (z g : Scalar Ω) :
    ⟪u.operator ho z,g⟫_ℝ = ∫ x in C, z x * g (F x) := by
  rw [L2.inner_def,← h.pair ho z g]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by simp [mul_comm]

theorem Transports.mass (h : Transports u F C) :
    volume.real u.active = volume.real C := by
  rw [h.active]
  exact u.area.measureReal_preimage h.meas.nullMeasurableSet

end SingleControl.Signed
