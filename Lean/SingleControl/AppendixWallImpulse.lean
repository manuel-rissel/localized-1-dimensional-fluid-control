module
public import SingleControl.AppendixWallImpulseIdentification

/-! # Terminal convergence from the estimates and cell-averaged moment balance -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough

variable {Ω Γ : Set Plane} {K T C M N b : ℝ}
  {dom : Domain Ω Γ} {m : DirichletModes Ω} {l : VelocityInterpolation Ω K}
  {u : ℕ → V Ω T} {U : ℕ → ℝ → H Ω} {w : V Ω T}
  {x' : ℕ → H Ω} {x : H Ω} {J : ℕ → ℝ → X Ω → ℝ}
  {F' D' : ℕ → Load Ω T} {F D : Load Ω T}
  {B' : ℕ → V Ω T →L[ℝ] Load Ω T} {B : V Ω T →L[ℝ] Load Ω T}
  {d : ℕ → Lp ℝ 2 (time T)}
  {f' : ℕ → Lp (H Ω) 2 (time T)} {f : Lp (H Ω) 2 (time T)}

/-- The pulse limit after establishing the uniform estimates and replacing the old
vorticity by cell averages. The generated drift may be nonzero and the wall loads
need only converge weakly. -/
theorem impulse_limit (a : Impulse m l C M u U x' F' J)
    (h : Moments dom m u J D' B')
    (hx : Tendsto x' atTop (𝓝 x)) (hD : WeakLoad D' D)
    (ha : ∀ n, DriftDistance (B' n) B (d n)) (hd : Tendsto d atTop (𝓝 0))
    (hF : WeakLoad F' F) (htan : x ∈ Solenoidal Ω)
    (hb : 0 < b) (hT : b < T) (hB : Bounded B N)
    (hf : Tendsto f' atTop (𝓝 f))
    (h₁ : ∀ n, BodyOnly b (F' n) (f' n))
    (h₂ : ∀ v, BodyOnly b (F + D + B v) f)
    (hj : ∀ n, ∀ t ∈ Icc b T, J n t = J n b) :
    ∃ w W z, Path l 1 x w (F + D + B w) W ∧ val Ω z = W T ∧
      (∀ n, val Ω (strongValue Ω (U n T)) = U n T) ∧
      Tendsto (fun n => strongValue Ω (U n T)) atTop (𝓝 z) := by
  refine (exists_path dom zero_lt_one (hb.trans hT) l htan hB (F + D)).elim fun w hw => ?_
  refine hw.elim fun W hw => ?_
  have hv := a.strong h hx hD ha hd hF htan (hb.trans hT).le hB (w := w) ⟨W,hw⟩
  exact ⟨w,W,strongValue Ω (W T),hw,variable_terminal_convergence (w := w) (u := u)
    (U := U) (W := W) (l := l) dom hb hT hf
    (a.free hb.le h₁ hj) (path_final hw hb.le (h₂ w)) hv⟩

end SingleControl.AppendixWall
