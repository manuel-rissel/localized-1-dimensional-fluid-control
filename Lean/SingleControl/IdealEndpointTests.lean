module
public import SingleControl.IdealEndpoint
public import SingleControl.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Auxiliary plans for the compact test sets of the wall endpoint theorem -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

open Planar.Approximation
variable {dom : Domain Ω Γ} {W : Set (TestSpace Ω)}


def testMap (D : Submodule ℝ (TestSpace Ω)) : D →ₗ[ℝ] Scalar Ω :=
  (TestSpace Ω).subtype.comp D.subtype

theorem regular_tests (D : Submodule ℝ (TestSpace Ω)) : Regular (E := D) (Ω := Ω) (testMap D) := by
  intro y
  obtain ⟨f,hf,_,_,he⟩ := y.val.property
  exact ⟨f,hf.continuous.continuousOn,he.symm⟩

/-- The targets and errors use exactly the test space and velocity norm
of Wall.SteerTests. No equality with the coupled single-control motion
is part of this definition. -/
structure TestPlan (dom : Domain Ω Γ) (ψ : Plane → ℝ)
    (P : Set (Data Ω T)) (W : Set (TestSpace Ω)) (b η ε : ℝ) where
  D : Submodule ℝ (TestSpace Ω)
  finite : FiniteDimensional ℝ D
  lift : C(W,D)
  agrees : ∀ y, (lift y).val = y.val
  a : ℝ
  start : a ∈ Ioo b T
  run : Plan dom ψ P (range lift) (testMap D) a η ε

theorem plan_tests (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x) (hm : ∃ x ∈ frontier Ω, ψ x ≠ 0)
    (hb : 0 ≤ b) (hbt : b < T) (hc : IsCompact P) (hW : TestSet W)
    (hη : 0 < η) (he : 0 < ε) : Nonempty (TestPlan dom ψ P W b η ε) := by
  obtain ⟨hW,D,hD,hWD⟩ := hW
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let lift : C(W,D) := ⟨fun y => ⟨y.val,hWD y.property⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨a,ha,ha'⟩ := exists_between hbt
  obtain ⟨u⟩ := plan (E := D) dom hψ hn hm (hb.trans_lt ha) ha' hc (regular_tests D)
    (isCompact_range lift.continuous) hη he
  exact ⟨D,hD,lift,fun _ => rfl,a,⟨ha,ha'⟩,u⟩

theorem TestPlan.target (u : TestPlan dom ψ P W b η ε) (y : W) :
    reconstruction dom.curl_bijective (testMap u.D (u.lift y)) =
      Wall.testVelocity dom y.val := by
  change reconstruction dom.curl_bijective (u.lift y).val.val =
    reconstruction dom.curl_bijective y.val.val
  rw [u.agrees]

theorem TestPlan.endpoint (u : TestPlan dom ψ P W b η ε) {p : Data Ω T} (hp : p ∈ P)
    (y : W) : ∃ v, u.run.ideal p (u.lift y) v ∧ ‖v-Wall.testVelocity dom y.val‖ < ε := by
  rw [← u.target y]
  exact u.run.endpoint hp (mem_range_self y)

end SingleControl.Injection
