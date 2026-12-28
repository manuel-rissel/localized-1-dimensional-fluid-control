module
public import SingleControl.SignedKick

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed probe directions from individual available wall profiles -/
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


variable {q : ℝ → ℝ} {Z : Plane → Plane}

theorem scalar (h : Available dom c Y φ q) (a : ℝ) : Available dom c Y φ (a • q) := by
  intro d η ε hd hη he K L _ _ _ _ _ _ X F A B I J hA hB G hG
  let C := fun i : L => fun t => a * B i t
  have hi := hB.inner
  rw [sub_self] at hi
  have hc : Cone.Background d d J C := by
    refine background (fun i => contDiff_const.mul (hB.valid i).smooth) hB.compact hi ?_ ?_
    · intro i
      exact (tsupport_mul_subset_right (f := fun _ => a) (g := B i)).trans (hB.common i)
    intro n
    unfold C
    simp_rw [iteratedDeriv_const_mul_field]
    exact continuous_const.mul (hB.joint n)
  apply h d η ε hd hη he K L X F A C I J hA hc G
  intro i
  filter_upwards [hG i] with t ht
  filter_upwards [ht] with y hy
  rw [hy,Pi.smul_apply,smul_eq_mul]
  unfold C
  ring

theorem weighted_baseline (hw : WeightedControl dom p Y p.u) (hq : Available dom c Y p.u q) :
    ∃ f : Switched.Stream, Weighted p p.u f ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ closure Ω, ‖Extension.field f.ψ x‖ ≤ M := by
  have ha := scalar hq 0
  rw [zero_smul] at ha
  obtain ⟨f,hf,_⟩ := hw 0 ha (by simpa using Inlet.inlet_trace p) (by simpa using nonzero p)
  obtain ⟨M,hM⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (Extension.field_smooth f.smooth).continuous.continuousOn
  exact ⟨f,by simpa using hf,max M 0,le_max_right _ _,fun x hx =>
    (hM x hx).trans (le_max_left _ _)⟩

/-- An arbitrary single available trace, with no assumption of a common
patch or of support strictly away from the endpoints. -/
def probes (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) : Fields :=
  {Z | ∃ q, Available dom c Y p.u q ∧ Inlet.Trace c q ∧
    ∃ s : Switched.Stream, Weighted p q s ∧ EqOn Z (Extension.field s.ψ) (closure Ω)}

theorem probes_sub : probes dom p Y ⊆ SingleControl.Chart.sources Ω (inlet c) := by
  rintro Z ⟨q,_,_,s,hs,hZ⟩
  refine ⟨s,hs.1,?_,hZ⟩
  intro x hx hn
  exact hs.2.2 x hx fun h => hn (image_mono Ioo_subset_Icc_self h)

/-- Avoid complete cancellation of the background without excluding a
trace proportional to it. The bounded correction costs order r in time r. -/
theorem adjust (p : Densities c) (q : ℝ → ℝ) (a : ℝ) :
    ∃ b : ℝ, ‖b‖ ≤ 1 ∧ ∃ y, (p.u+(a+b) • q) y ≠ 0 := by
  obtain ⟨y,hy⟩ := nonzero p
  by_cases he : p.u y + a * q y = 0
  · refine ⟨1,by simp,y,?_⟩
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,one_mul,← add_assoc,he,zero_add]
    intro hz
    exact hy (by simpa [hz] using he)
  exact ⟨0,by simp,y,by simpa using he⟩

end SingleControl.Signed
