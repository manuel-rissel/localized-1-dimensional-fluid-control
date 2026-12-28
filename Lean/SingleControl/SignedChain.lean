module
public import SingleControl.SignedCollarWalk
public import SingleControl.MeshKick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact composition of physical impulses with truncation -/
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


open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Separate
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}


variable {m : Cut.OutwardLift p Y} {I : Set ℝ} {ℓ ℓ' : ℝ}

def chain (u v : Cut.Passage Ω) : Cut.Passage Ω where
  active := v.active ∩ v.back ⁻¹' u.active
  back := u.back ∘ v.back
  meas := v.meas.inter (v.area.measurable u.meas)
  area := u.area.comp v.area
  stays := fun _ hx => u.stays hx.2

theorem chain_apply (u v : Cut.Passage Ω) (f : Plane → ℝ) :
    (chain u v).apply f = v.apply (u.apply f) := by
  funext x
  by_cases hv : x ∈ v.active
  · by_cases hu : v.back x ∈ u.active <;> simp [Cut.Passage.apply,chain,hv,hu]
  simp [Cut.Passage.apply,chain,hv]

theorem chain_operator (u v : Cut.Passage Ω) (ho : IsOpen Ω) :
    (chain u v).operator ho = (v.operator ho).comp (u.operator ho) := by
  apply ContinuousLinearMap.ext
  intro z
  apply Lp.ext
  refine ((chain u v).act_ae ho z).trans ?_
  rw [chain_apply]
  exact ((v.act_ae ho _).trans (v.congr ho (u.act_ae ho z))).symm

theorem chain_kick
    (hu : Mesh.Kick dom c Y φ (u.operator dom.isOpen) (-ℓ) ℓ)
    (hv : Mesh.Kick dom c Y φ (v.operator dom.isOpen) (-ℓ') ℓ') :
    Mesh.Kick dom c Y φ ((chain u v).operator dom.isOpen) (-(ℓ+ℓ')) (ℓ+ℓ') := by
  rw [chain_operator,neg_add]
  intro a d T η ε
  exact Mesh.Kick.comp hu hv

end SingleControl.Signed
