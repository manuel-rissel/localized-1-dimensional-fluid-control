module
public import SingleControl.PulseRestartInterval

/-! # Joining the scalar and velocity equations at a transport time -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall SingleControl.Mesh
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {v : H1 Ω} {s : Switched.Stream}
  {a b T K C : ℝ} {l : VelocityInterpolation Ω K} {D : Load Ω T}
  {F : ℝ → H Ω} {α : ℝ → ℝ} {g : ℝ → Plane → ℝ}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {x y : Scalar Ω} {n : ℕ}


variable {w : ℝ → Scalar Ω} {τ m : Fin n → ℝ}
  {Q : Fin n → Scalar Ω → Scalar Ω} {r : Fin n → Scalar Ω}

/-- The left state and the scalar equation up to a jump. The lower mark
m allows a later argument to restrict this solution to an enlarged slot. -/
def Link (dom : Domain Ω Γ) (s : Switched.Stream) (F : ℝ → H Ω)
    (α : ℝ → ℝ) (g : ℝ → Plane → ℝ) (w : ℝ → Scalar Ω)
    (a m b : ℝ) (r : Scalar Ω) (Q : Scalar Ω → Scalar Ω) :=
  w b = Q r ∧ ∃ c x z R u, a ≤ c ∧ c ≤ m ∧ c < b ∧
    Sol dom s c b F α g x z R u ∧ z (b-c) = r ∧ EqOn w (fun t => z (t-c)) (Ico c b)

def kick {ι : Type} (dom : Domain Ω Γ) (Q : ι → Scalar Ω → Scalar Ω)
    (r : ι → Scalar Ω) (i : ι) :=
  recover dom (Q i (r i)) - recover dom (r i)

theorem jet_graft (dom : Domain Ω Γ) (b : ℝ) (z w : ℝ → Scalar Ω) :
    jet dom (graft b z w) = graft b (jet dom z) (jet dom w) := by
  ext1 t
  by_cases h : t < b
  · rw [graft_left h,jet,graft_left h]; rfl
  rw [graft_right (not_lt.mp h),jet,graft_right (not_lt.mp h)]; rfl

theorem value_graft (dom : Domain Ω Γ) (b : ℝ) (z w : ℝ → Scalar Ω) :
    value dom (graft b z w) = graft b (value dom z) (value dom w) := by
  ext1 t
  by_cases h : t < b
  · rw [graft_left h,value,graft_left h]; rfl
  rw [graft_right (not_lt.mp h),value,graft_right (not_lt.mp h)]; rfl

theorem join {z : ℝ → Scalar Ω}
    {p : Fin (n+1) → ℝ} {q : Fin (n+1) → Scalar Ω → Scalar Ω}
    {r : Fin (n+1) → Scalar Ω} (hp : StrictMono p) (ha : a < p 0) (ht : p 0 < T)
    (e : IntervalLaw l D M a (p 0) (jet dom z) (value dom z)
      (recover dom x) (recover dom (r 0)))
    (h : Balance l D M (p 0) (jet dom w) (value dom w)
      (recover dom (q 0 (r 0))) (recover dom y) (fun i : Fin n => p i.succ)
      (fun i => kick dom q r i.succ)) :
    Balance l D M a (jet dom (graft (p 0) z w)) (value dom (graft (p 0) z w))
      (recover dom x) (recover dom y) p (kick dom q r) := by
  rw [jet_graft,value_graft]
  refine Balance.cons (x := tangent dom x) hp ha ht e ?_
  have he : recover dom (r 0) + kick dom q r 0 = recover dom (q 0 (r 0)) :=
    by unfold kick; abel
  rw [he]
  exact h

end SingleControl.PulseRestart
