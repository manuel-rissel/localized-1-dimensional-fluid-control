module
public import SingleControl.IdealEndpointPhysical
public import SingleControl.LastCutFinish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joining smooth wall controls with a common bound on the primitive -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


theorem before (h : Admissible T b η α) (ht : t ≤ b) : α t = 0 :=
  Function.notMem_support.mp fun hn => (h.support (subset_tsupport _ hn)).1.not_ge ht

theorem after_time (h : Admissible T b η α) (ht : T ≤ t) : α t = 0 :=
  Function.notMem_support.mp fun hn => (h.support (subset_tsupport _ hn)).2.not_ge ht

theorem before_integral (h : Admissible T b η α) (hb : 0 ≤ b) (ht : t ≤ b) :
    (∫ s in (0:ℝ)..t, α s) = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
    intervalIntegral.integral_zero
  exact fun _ hs => before h (hs.2.trans (max_le hb ht))

theorem after_integral (h : Admissible T b η α) (ht : T ≤ t) :
    (∫ s in (0:ℝ)..t, α s) = 0 := by
  have he : (∫ s in T..t, α s) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le ht]
    exact fun _ hs => after_time h hs.1
  have hc := h.smooth.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 T)
    (hc.intervalIntegrable T t),h.zero,he,add_zero]

theorem append (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ T)
    (hα : Admissible b a η α) (hβ : Admissible T b η β) :
    Admissible T a η (α+β) := by
  refine ⟨hα.smooth.add hβ.smooth,hα.compact.add hβ.compact,
    (tsupport_add _ _).trans (union_subset (hα.support.trans (Ioo_subset_Ioo_right hbt))
      (hβ.support.trans (Ioo_subset_Ioo_left hab))),?_,?_⟩
  · simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hα.smooth.continuous.intervalIntegrable _ _)
      (hβ.smooth.continuous.intervalIntegrable _ _),after_integral hα hbt,hβ.zero,add_zero]
  intro t ht
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (hα.smooth.continuous.intervalIntegrable _ _)
    (hβ.smooth.continuous.intervalIntegrable _ _)]
  rcases le_total t b with h|h
  · rw [before_integral hβ (ha.trans hab) h,add_zero]
    exact hα.small t ⟨ht.1,h⟩
  rw [after_integral hα h,zero_add]
  exact hβ.small _ ht

theorem append_family (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ T)
    {A B : K → ℝ → ℝ} (hA : Family K b a η A) (hB : Family K T b η B) :
    Family K T a η (fun y => A y + B y) := by
  obtain ⟨J,hJ,hj,hs⟩ := hA.common
  obtain ⟨I,hI,hi,hr⟩ := hB.common
  refine ⟨fun y => append ha hab hbt (hA.valid y) (hB.valid y),
    ⟨J ∪ I,hJ.union hI,union_subset (hj.trans (Ioo_subset_Ioo_right hbt))
      (hi.trans (Ioo_subset_Ioo_left hab)),fun y =>
        (tsupport_add _ _).trans (union_subset_union (hs _) (hr _))⟩,?_⟩
  intro k
  apply ((hA.joint k).add (hB.joint k)).congr
  rintro ⟨y,s⟩
  have h₁ : ContDiff ℝ k (A y) := (hA.valid y).smooth.of_le (by simp)
  have h₂ : ContDiff ℝ k (B y) := (hB.valid y).smooth.of_le (by simp)
  exact (iteratedDeriv_add (h₁.contDiffAt (x := s)) h₂.contDiffAt).symm

theorem silent (K : Type) [TopologicalSpace K] (hη : 0 < η) (a T : ℝ) :
    Family K T a η (fun _ => 0) := by
  refine ⟨fun _ => ⟨contDiff_const,?_,?_,?_,?_⟩,⟨∅,isCompact_empty,empty_subset _,?_⟩,?_⟩
  · simp [HasCompactSupport]
  · simp
  · simp
  · intro t _
    simpa using hη
  · simp
  · intro n
    have h : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_const
    exact (h.continuous_iteratedDeriv n (by simp)).comp continuous_snd

end SingleControl.JointWall
