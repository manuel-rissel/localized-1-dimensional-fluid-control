module
public import SingleControl.JointWallBounded

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Rescaling bounded data and restricting compact terminal force families -/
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


theorem reduced_cost (hν : 0 < ν) (hT : 0 < T) (F : ℝ → H Ω) :
    Reset.cost (reduced ν F) 0 (ν*T) = ‖(ν^2)⁻¹‖^2 * (ν * Reset.cost F 0 T) := by
  rw [← slow_cost hν hT]
  unfold Reset.cost reduced
  simp_rw [norm_smul,mul_pow,integral_const_mul]

theorem BoundedData.reduced_data (h : BoundedData T D) (hν : 0 < ν) (hT : 0 < T) :
    BoundedData (ν*T) (reducedInput ν '' D) := by
  obtain ⟨R,S,h⟩ := h
  refine ⟨‖ν⁻¹‖^2 * R,‖(ν^2)⁻¹‖^2 * (ν*S),?_⟩
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨hx,hf,hx',hf'⟩ := h r hr
  refine ⟨(Solenoidal Ω).smul_mem ν⁻¹ hx,(slow_mem hν hf).const_smul (ν^2)⁻¹,?_,?_⟩
  · change ‖ν⁻¹ • r.1‖^2 ≤ _
    rw [norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_left hx' (sq_nonneg _)
  change Reset.cost (reduced ν r.2) 0 _ ≤ _
  rw [reduced_cost hν hT]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf' hν.le) (sq_nonneg _)

theorem CompactTail.reduced_data (h : CompactTail a d D) (hν : 0 < ν) (hd : 0 < d) :
    CompactTail (ν*a) (ν*d) (reducedInput ν '' D) := by
  obtain ⟨Q,hQ,h⟩ := h
  obtain ⟨R,hR⟩ := reduced_drive Ω hν hd
  refine ⟨_,hQ.image R.continuous,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨f,hf,he⟩ := h r hr
  refine ⟨_,mem_image_of_mem R hf,?_⟩
  filter_upwards [hR _ _ he] with t ht
  change R f t = reduced ν r.2 (ν*a+t)
  rw [ht,reduced,reduced,add_div,mul_div_cancel_left₀ _ hν.ne']

theorem CompactTail.later {s : ℝ} (h : CompactTail s (T-s) D)
    (hs : s ≤ a) (ha : a < T) : CompactTail a (T-a) D := by
  obtain ⟨Q,hQ,h⟩ := h
  have hd : 0 ≤ T-a := (sub_pos.mpr ha).le
  have ht : a-s+(T-a) ≤ T-s := by linarith
  obtain ⟨R,hR⟩ := restrict_drive Ω (sub_nonneg.mpr hs) hd ht
  refine ⟨_,hQ.image R.continuous,?_⟩
  intro r hr
  obtain ⟨f,hf,he⟩ := h r hr
  refine ⟨_,mem_image_of_mem R hf,?_⟩
  filter_upwards [hR f,shift_ae (sub_nonneg.mpr hs) ht he] with t ht ht'
  rw [ht,ht',← add_assoc,add_sub_cancel]

end SingleControl.JointWall
