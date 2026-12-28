module
public import SingleControl.JointWallFree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Recovering the physical velocity and both Green identities -/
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


theorem Acts.endpoint (h : Acts dom c Y φ 0 T F α x q) (hY : ProfileLift m Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (ha : 0 < a) (ht : a < T)
    (hα : Admissible T a η α) {f : Drive Ω T} (hf : ⇑f =ᵐ[time T] F) :
    Ends m φ 1 T x.val F α (reconstruction dom.curl_bijective q) := by
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨g,hg⟩ := joint_trace hφ hα.smooth.continuous T
  obtain ⟨B,hB,hb⟩ := hY.velocity dom hα.smooth.continuous T
  obtain ⟨v,U,hu⟩ := solve dom zero_lt_one (ha.trans ht) l x.property hb hB f
    (wallSignal_trace dom g)
  have hi : U 0 = x.val := by
    obtain ⟨_,_,_,_,hw⟩ := hu.2
    exact Path.initial hw
  have hz := h U (run_of_solution dom hY hα.smooth.continuous hf hg (x := x) hu) hi
  obtain ⟨w,hw,he⟩ := one_profile_endpoint dom hY hφ hne zero_lt_one ha ht hα.smooth
    (hα.support.trans Ioo_subset_Icc_self) hf hg hu
  have h' : w = reconstruction dom.curl_bijective q :=
    val_injective dom.isOpen (hw.trans hz)
  rwa [h'] at he

theorem earlier {A : K → ℝ → ℝ} (h : Family K T a η A) (hb : b ≤ a) :
    Family K T b η A := by
  obtain ⟨J,hJ,hj,hs⟩ := h.common
  exact ⟨fun y => { h.valid y with support := (h.valid y).support.trans (Ioo_subset_Ioo_left hb) },⟨J,hJ,hj.trans (Ioo_subset_Ioo_left hb),hs⟩,h.joint⟩

end SingleControl.JointWall
