module
public import SingleControl.CalibrationRedistribute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Exact scalar cancellation on the arclength cells -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

variable {κ k M : ℝ} {H V : ℝ → ℝ}

open SingleControl.Pulse.Cartesian
open LocalizedBoundary.Spatial (Plane)
variable {A E S : Set Plane} {F : Plane → Plane} {f : Frame L} {ξ : Plane → ℝ}

variable {Y : Plane → Plane} {W : Flow}

variable {A₀ : ℝ} {κ₀ ψ φ : ℝ → ℝ}

namespace Tiles
variable (g : Tiles L ℓ r R A₀ p u a κ₀ ψ φ)

omit [Fintype ι] in
theorem finite (i : ι) : volume (g.region i) < ⊤ :=
  lt_of_le_of_lt (measure_mono (g.inner i)) (by simp)

omit [Fintype ι] in
theorem atom_integrable (i : ι) : IntegrableOn (g.atom i) (g.region i) := by
  apply IntegrableOn.of_bound (g.finite i)
    ((measurable_const.mul (g.shape i)).sub g.trace).aestronglyMeasurable (R/r*R+R)
  filter_upwards [ae_restrict_mem (g.measured i)] with s hs using g.atom_bound hs

omit [Fintype ι] in
theorem atom_zero (i : ι) : (∫ s in g.region i, g.atom i s) = 0 := by
  by_cases hi : (g.region i).Nonempty
  · have hc := g.controls i hi
    have hχ : IntegrableOn (g.window i) (g.region i) := by
      apply IntegrableOn.of_bound (g.finite i) (g.shape i).aestronglyMeasurable R
      filter_upwards [ae_restrict_mem (g.measured i)] with s hs using g.size i s hs
    have hψ : IntegrableOn ψ (g.region i) := by
      apply IntegrableOn.of_bound (g.finite i) g.trace.aestronglyMeasurable R
      filter_upwards [ae_restrict_mem (g.measured i)] with s hs using g.bounded s (g.inner i hs)
    unfold atom
    rw [integral_sub (hχ.const_mul _) hψ,integral_const_mul,ratio,
      div_mul_cancel₀ _ ((mul_pos g.lo g.width).trans_le hc.window).ne',sub_self]
  rw [not_nonempty_iff_eq_empty.mp hi,setIntegral_empty]

omit [Fintype ι] in
theorem anchor_integrable (n : ℝ → ℝ) (i : ι) :
    Integrable ((g.region i).indicator (fun s => n (g.center i) * g.atom i s)) := by
  rw [integrable_indicator_iff (g.measured i)]
  exact (g.atom_integrable i).const_mul _

def frozen (n : ℝ → ℝ) (s : ℝ) :=
  ∑ i, (g.region i).indicator (fun t => n (g.center i) * g.atom i t) s

theorem frozen_integrable (n : ℝ → ℝ) :
    IntegrableOn (g.frozen n) (Ico (0:ℝ) L) :=
  (integrable_finsetSum _ (fun i _ =>
    g.anchor_integrable n i)).integrableOn

theorem frozen_zero (n : ℝ → ℝ) : (∫ s in Ico (0:ℝ) L, g.frozen n s) = 0 := by
  unfold frozen
  rw [integral_finsetSum _ (fun i _ =>
    (g.anchor_integrable n i).integrableOn)]
  apply Finset.sum_eq_zero
  intro i _
  rw [setIntegral_indicator (g.measured i),inter_eq_right.mpr (g.inner i),
    integral_const_mul,g.atom_zero i,mul_zero]

theorem frozen_diff {n : ℝ → ℝ}
    (hn : ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L, |n s-n t| ≤ M*|s-t|)
    (hM : 0 ≤ M) (hs : s ∈ Ico (0:ℝ) L) :
    |n s*g.deviation s - g.frozen n s| ≤ M*(R*ℓ)*(R/r*R+R) := by
  have hℓ := g.width
  have hr := g.lo
  have hR := g.hi
  unfold frozen
  by_cases h : ∃ i, s ∈ g.region i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i,indicator_of_mem hi,g.dev_on hi,← sub_mul,abs_mul]
    · exact mul_le_mul ((hn _ (Ico_subset_Icc_self hs) _ (g.middle i)).trans
        (mul_le_mul_of_nonneg_left (g.small i s hi) hM)) (g.atom_bound hi)
        (abs_nonneg _) (by positivity)
    · exact fun j _ hj => indicator_of_notMem (fun x => hj (g.disjoint s j i x hi)) _
    simp
  have hh := not_exists.mp h
  rw [g.dev_off hh,Finset.sum_eq_zero (fun i _ => indicator_of_notMem (hh i) _),
    mul_zero,sub_zero,abs_zero]
  positivity

theorem dev_integrable {n : ℝ → ℝ} (hc : Continuous n) : IntegrableOn (fun s => n s*g.deviation s) (Ico (0:ℝ) L) := by
  have hc' := (hc.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc (a := (0:ℝ)) (b := L))).mono_set Ico_subset_Icc_self
  have h' := hc'.bdd_mul g.measured_deviation.aestronglyMeasurable (c := R/r*R+R) (by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs using g.dev_bound hs)
  exact h'.congr (Eventually.of_forall fun s => mul_comm _ _)

theorem paired {n : ℝ → ℝ} (hc : Continuous n)
    (hn : ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L, |n s-n t| ≤ M*|s-t|)
    (hM : 0 ≤ M) (hL : 0 < L) :
    |∫ s in Ico (0:ℝ) L, n s*g.deviation s| ≤ M*(R*ℓ)*(R/r*R+R)*L := by
  have hi := g.dev_integrable hc
  have hh : (∫ s in Ico (0:ℝ) L, n s*g.deviation s) =
      (∫ s in Ico (0:ℝ) L, n s*g.deviation s) - ∫ s in Ico (0:ℝ) L, g.frozen n s := by
    rw [g.frozen_zero n,sub_zero]
  rw [hh,← integral_sub hi (g.frozen_integrable n),← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (by simp)
    (fun s hs => g.frozen_diff hn hM hs)).trans_eq ?_
  rw [Real.volume_real_Ico_of_le hL.le,sub_zero]

end Tiles

end SingleControl.Calibration
