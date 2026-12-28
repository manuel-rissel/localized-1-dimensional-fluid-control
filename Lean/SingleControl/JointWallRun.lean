module
public import SingleControl.JointWall

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The variational equation on subintervals of a joint scalar control -/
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


/-- Record the equations on all positive subintervals, in local time.
The clock in both wall terms is the same, as is the body force. -/
def Run (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (a b : ℝ) (F : ℝ → H Ω) (α : ℝ → ℝ) (U : ℝ → H Ω) : Prop :=
  ∀ s D, a ≤ s → 0 < D → s+D ≤ b →
    ∃ M, ∃ l : VelocityInterpolation Ω M, ∃ (f : Drive Ω D) (g : Signals c D) (v : V Ω D),
      (⇑f =ᵐ[time D] fun t => F (s+t)) ∧
      JointTrace c φ (fun t => α (s+t)) g ∧
      Solution l 1 (U s) (fun t => α (s+t) • Y) f (wallSignal dom c D g) v
        (fun t => U (s+t))

theorem run_of_solution (dom : Domain Ω Γ) (hY : ProfileLift m Y)
    (hα : Continuous α) {M : ℝ} {l : VelocityInterpolation Ω M}
    {f : Drive Ω T} {g : Signals c T} {v : V Ω T}
    (hf : ⇑f =ᵐ[time T] F) (hg : JointTrace c φ α g)
    (hu : Solution l 1 x.val (fun t => α t • Y) f (wallSignal dom c T g) v U) :
    Run dom c Y φ 0 T F α U := by
  intro s D hs _ he
  obtain ⟨f',hf'⟩ := shift_Lp hs he f
  obtain ⟨g',hg'⟩ := shift_Lp hs he g
  have hc : Continuous (fun t : ℝ => α (s+t)) := hα.comp (continuous_const.add continuous_id)
  obtain ⟨B,_,hb⟩ := hY.velocity dom hc D
  obtain ⟨w,_,hw⟩ := hu.shift dom.isOpen hs he hb (EventuallyEq.rfl) hf'
    (shift_arc dom hs he hg')
  refine ⟨M,l,f',g',w,hf'.trans (shift_ae hs he hf),?_,hw⟩
  filter_upwards [hg',shift_ae hs he hg] with t ht ht'
  rw [ht]
  exact ht'

theorem Run.part (h : Run dom c Y φ a T F α U) (hab : a ≤ b) (ht : t ≤ T)
    (he : EqOn α β (Icc b t)) : Run dom c Y φ b t F β U := by
  intro s D hs hd hs'
  obtain ⟨M,l,f,g,v,hf,hg,hu⟩ := h s D (hab.trans hs) hd (hs'.trans ht)
  have he' : ∀ᵐ r ∂time D, α (s+r) = β (s+r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact he ⟨hs.trans (le_add_of_nonneg_right hr.1),(add_le_add_right hr.2 _).trans hs'⟩
  refine ⟨M,l,f,g,v,hf,?_,?_⟩
  · filter_upwards [hg,he'] with r hr hr'
    exact hr.trans (by rw [hr'])
  refine ⟨hu.1,?_⟩
  obtain ⟨L,B,hL,hB,hv⟩ := hu.2
  refine ⟨L,B,?_,hB,hv⟩
  filter_upwards [hL,he'] with r hr hr'
  rw [← hr']
  exact hr

/-- The local endpoint of a prescribed motion. An actual solution
on the full time interval supplies every local trajectory. -/
def Acts (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (a b : ℝ) (F : ℝ → H Ω) (α : ℝ → ℝ) (x : Solenoidal Ω) (q : Scalar Ω) : Prop :=
  ∀ U, Run dom c Y φ a b F α U → U a = x.val → U b = (recover dom q).val

theorem Acts.append (hα : Admissible b a η α) (hβ : Admissible T b η β)
    (hab : a ≤ b) (hbt : b ≤ T)
    (h : Acts dom c Y φ a b F α x q)
    (h' : Acts dom c Y φ b T F β (recover dom q) z) :
    Acts dom c Y φ a T F (α+β) x z := by
  intro U hU hx
  have h₁ : EqOn (α+β) α (Icc a b) := fun _ ht => by
    rw [Pi.add_apply,before hβ ht.2,add_zero]
  have h₂ : EqOn (α+β) β (Icc b T) := fun _ ht => by
    rw [Pi.add_apply,after_time hα ht.1,zero_add]
  exact h' U (hU.part hab le_rfl h₂) (h U (hU.part le_rfl hbt h₁) hx)

end SingleControl.JointWall
