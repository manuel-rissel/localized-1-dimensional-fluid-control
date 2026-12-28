module
public import SingleControl.AppendixEstimatesPath

/-! Intrinsic order of the Sobolev trace on a wall patch. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Wall.Kinetic SingleControl.DriftCompare SingleControl.AppendixWall
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {φ : Plane → ℝ} {x : Plane}

/-- Order on H¹ modulo H¹₀. A wall bound is imposed by testing against
every smooth upper bound for the prescribed function on the wall. -/
def TraceLE (u : Scalar Ω) (b : Plane → ℝ) : Prop :=
  ∀ (v : Scalar Ω) (G : H Ω) (g : Plane → ℝ), LiftGraph v G g →
    (∀ y ∈ frontier Ω, b y ≤ g y) → NonpositiveTrace (u-v)

/-- The upper bound on each sign is zero on the open ball, and M elsewhere. -/
def cap (x : Plane) (R M : ℝ) (y : Plane) :=
  if ‖vector y - vector x‖ < R then 0 else M

theorem trace_le {u : Scalar Ω} {G : H Ω} {b : Plane → ℝ}
    (dom : Domain Ω Γ) (hp : LiftGraph u G φ) (h : ∀ y ∈ frontier Ω, φ y ≤ b y) :
    TraceLE u b := by
  intro v V g hg hb
  have hl : LiftGraph (u-v) (G-V) (fun y => φ y - g y) := by
    simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using hp.add (hg.smul (-1))
  obtain ⟨hf,r,Q,hr,he,he'⟩ := hl
  obtain ⟨P,hP,_⟩ := positive_graph dom.isOpen dom.bounded hr hf
    (fun y hy => sub_nonpos.mpr ((h y hy).trans (hb y hy))) he he'
  exact ⟨P,hP⟩

theorem trace_bound {u : Scalar Ω} {G : H Ω}
    (dom : Domain Ω Γ) (hp : LiftGraph u G φ)
    (h : ∀ y ∈ frontier Ω, |φ y| ≤ M ∧ (‖vector y - vector x‖ < R → φ y = 0)) :
    TraceLE u (cap x R M) ∧ TraceLE (-u) (cap x R M) := by
  have hh : ∀ y ∈ frontier Ω, |φ y| ≤ cap x R M y := by
    intro y hy
    unfold cap
    split_ifs with h'
    · rw [(h y hy).2 h',abs_zero]
    exact (h y hy).1
  have hn : LiftGraph (-u) (-G) (fun y => -φ y) := by
    simpa only [neg_one_smul,neg_one_mul] using hp.smul (-1)
  exact ⟨trace_le dom hp (fun y hy => (le_abs_self _).trans (hh y hy)),
    trace_le dom hn (fun y hy => (neg_le_abs _).trans (hh y hy))⟩

end SingleControl.AppendixEstimates.Passage
