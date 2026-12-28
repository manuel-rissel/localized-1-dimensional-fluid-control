module
public import SingleControl.JointWallBoundary

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reusing a common terminal experiment after a free prefix -/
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


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


variable {P : Set (Data Ω T)} {D : Set (H Ω × (ℝ → H Ω))}


theorem Acts.delay_run (h : Acts dom c Y φ 0 d (fun t => F (a+t)) α x q) :
    Acts dom c Y φ a (a+d) F (delay a α) x q := by
  intro U hU hx
  refine h (fun t => U (a+t)) ?_ (by simpa only [add_zero] using hx)
  intro s D hs hd he
  obtain ⟨M,l,f,g,v,hf,hg,hu⟩ := hU (a+s) D (le_add_of_nonneg_right hs) hd
    (by rw [add_assoc]; exact add_le_add_right he _)
  refine ⟨M,l,f,g,v,?_,?_,?_⟩
  · simpa only [add_assoc] using hf
  · simpa only [add_assoc,delay,add_sub_cancel_left] using hg
  simpa only [add_assoc,delay,add_sub_cancel_left] using hu

theorem Acts.after_gap (h : Acts dom c Y φ 0 d (fun t => F (a+t)) α (recover dom q) z)
    (ha : 0 < a) (hd : 0 < d) (hη : 0 < η) (hα : Admissible (a+d) a η (delay a α))
    (hg : Gap 1 a F x q) :
    Acts dom c Y φ 0 (a+d) F (delay a α) x z := by
  have hh := initial_acts dom c Y φ ha hg
  simpa only [zero_add] using hh.append ((silent Unit hη 0 _).valid ()) hα ha.le
    (le_add_of_nonneg_right hd.le) h.delay_run

/-- An independent compact set containing every state and force
restriction after a positive free prefix. -/
def Starts (dom : Domain Ω Γ) (a : ℝ) (P : Set (Data Ω d)) (D : Set (H Ω × (ℝ → H Ω))) :=
  ∀ r ∈ D, ∃ x : Solenoidal Ω, x.val = r.1 ∧ MemLp r.2 2 (time (a+d)) ∧
    ∃ q, Gap 1 a r.2 x q ∧ ∃ p ∈ P, p.1 = recover dom q ∧
      ⇑p.2 =ᵐ[time d] (fun t => r.2 (a+t))

end SingleControl.JointWall
