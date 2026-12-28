module
public import SingleControl.JointWallForce

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Moving a local joint family to its prescribed time slot -/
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


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


def delay (a : ℝ) (α : ℝ → ℝ) (t : ℝ) := α (t-a)

theorem delayed_integral (ha : 0 ≤ a) (h : Admissible d 0 η α) (t : ℝ) :
    (∫ s in (0:ℝ)..t, delay a α s) = ∫ s in (0:ℝ)..(t-a), α s := by
  unfold delay
  have hc := h.smooth.continuous
  rw [intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable 0 _),intervalIntegral.integral_symm 0 (0-a),
    before_integral h le_rfl (sub_le_self 0 ha),neg_zero,zero_add]

theorem delayed_support {J : Set ℝ} (h : tsupport α ⊆ J) (a : ℝ) :
    tsupport (delay a α) ⊆ (fun t => a+t) '' J := by
  intro t ht
  exact ⟨t-a,h (tsupport_comp_subset_preimage α (continuous_id.sub continuous_const) ht),
    add_sub_cancel _ _⟩

theorem delayed_family (ha : 0 ≤ a) (hd : 0 < d) (h : Family K d 0 η A) :
    Family K (a+d) a η (fun k => delay a (A k)) := by
  obtain ⟨J,hJ,hj,hs⟩ := h.common
  have hc := hJ.image (continuous_const.add continuous_id : Continuous (fun t => a+t))
  have hi : (fun t => a+t) '' J ⊆ Ioo a (a+d) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨lt_add_of_pos_right _ (hj ht).1,add_lt_add_right (hj ht).2 _⟩
  refine ⟨?_,⟨_,hc,hi,fun k => delayed_support (hs k) a⟩,?_⟩
  · intro k
    have hα := h.valid k
    refine ⟨hα.smooth.comp (contDiff_id.sub contDiff_const),
      hc.of_isClosed_subset (isClosed_tsupport _) (delayed_support (hs k) a),
      (delayed_support (hs k) a).trans hi,?_,?_⟩
    · rw [delayed_integral ha hα,add_sub_cancel_left,hα.zero]
    intro t ht
    rw [delayed_integral ha hα]
    rcases le_total t a with hta|hta
    · rw [before_integral hα le_rfl (sub_nonpos.mpr hta)]
      simpa using hα.small 0 (left_mem_Icc.mpr hd.le)
    exact hα.small _ ⟨sub_nonneg.mpr hta,sub_le_iff_le_add'.mpr ht.2⟩
  intro n
  apply ((h.joint n).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).congr
  rintro ⟨k,t⟩
  exact (congrFun (iteratedDeriv_comp_sub_const n (A k) a) t).symm

end SingleControl.JointWall
