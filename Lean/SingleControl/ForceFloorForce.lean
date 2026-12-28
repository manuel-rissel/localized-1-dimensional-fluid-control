module
public import SingleControl.ForceFloorSeries

/-! # Extension by zero and exact L² cost on the original clock -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Reset
variable {s δ : ℝ} {F : ℝ → H Ω}

def move (s : ℝ) (F : ℝ → H Ω) (t : ℝ) := F (s+t)

theorem move_mem (hs : 0 ≤ s) (hδ : 0 ≤ δ) (ht : s+δ = T) (hf : MemLp F 2 τ) :
    MemLp (move s F) 2 (volume.restrict (Icc 0 δ)) := by
  have hh := Planar.Interior.Passage.shift_force hs (le_add_of_nonneg_right hδ) ht.le hf
  rw [add_sub_cancel_left] at hh
  exact hh

theorem move_cost (hs : 0 ≤ s) (hδ : 0 ≤ δ) (ht : s+δ = T) (hf : MemLp F 2 τ) :
    (∫ t in Icc 0 δ, ‖move s F t‖^2) ≤ cost F 0 T := by
  unfold move
  rw [integral_Icc_eq_integral_Ioo,← cost,cost_shift _ _ hδ,add_zero,ht]
  exact cost_mono (Ioo_subset_Ioo_left hs) hf

theorem add_cost {G : ℝ → H Ω} (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) :
    cost (F+G) 0 T ≤ 2 * (cost F 0 T + cost G 0 T) := by
  have hi : Integrable (fun t => ‖F t‖^2) τ := hf.integrable_norm_pow (by norm_num)
  have hj : Integrable (fun t => ‖G t‖^2) τ := hg.integrable_norm_pow (by norm_num)
  have hk : Integrable (fun t => ‖(F+G) t‖^2) τ := (hf.add hg).integrable_norm_pow (by norm_num)
  simp only [cost,← integral_Icc_eq_integral_Ioo]
  have h := integral_mono hk ((hi.add hj).const_mul 2) (by
    intro t
    simp only [Pi.add_apply]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F t) (G t)) 2,
      sq_nonneg (‖F t‖ - ‖G t‖)])
  rw [integral_const_mul, integral_add' hi hj] at h
  exact h

namespace Pulse

def start (P : Pulse Ω ν T) := T - P.δ

theorem start_pos (P : Pulse Ω ν T) : 0 < P.start := sub_pos.mpr P.small.2

theorem stop (P : Pulse Ω ν T) : P.start + P.δ = T := sub_add_cancel T _

theorem start_lt (P : Pulse Ω ν T) : P.start < T := sub_lt_self _ P.small.1

def force (P : Pulse Ω ν T) (R : ℝ) :=
  (Ioo P.start T).indicator (fun t => P.localForce R (t-P.start))

theorem force_zero (P : Pulse Ω ν T) (R : ℝ) {t : ℝ} (ht : t ≤ P.start) :
    P.force R t = 0 := indicator_of_notMem (fun h => ht.not_gt h.1) _

theorem force_active (P : Pulse Ω ν T) (R : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 P.δ) :
    P.force R (P.start+t) = P.localForce R t := by
  have hh : P.start+t ∈ Ioo P.start T :=
    ⟨lt_add_of_pos_right _ ht.1,(add_lt_add_right ht.2 _).trans_eq P.stop⟩
  rw [force,indicator_of_mem hh,add_sub_cancel_left]

theorem force_mem (P : Pulse Ω ν T) (R : ℝ) : MemLp (P.force R) 2 τ := by
  have ht := translate_measure P.start P.δ
  rw [P.stop] at ht
  rw [force,memLp_indicator_iff_restrict measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left P.start_pos.le))]
  exact ((P.local_mem R).mono_measure
    (Measure.restrict_mono_set _ Ioo_subset_Icc_self)).comp_measurePreserving ht

theorem force_cost (P : Pulse Ω ν T) (dom : Domain Ω Γ) (hν : 0 < ν) (R : ℝ) :
    cost (P.force R) 0 T = R^2 := by
  have h : cost (P.force R) 0 P.start = 0 := by
    rw [cost]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [P.force_zero R ht.2.le]
  have h' : cost (P.force R) P.start T = R^2 := by
    have he := cost_shift (P.force R) P.start P.small.1.le
    rw [add_zero,P.stop] at he
    rw [← he,cost,← P.local_cost dom hν R,integral_Icc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => by rw [P.force_active R ht])
  have hj := cost_add P.start_pos.le P.start_lt.le (P.force_mem R)
  rw [h,h',zero_add] at hj
  exact hj

end Pulse

end SingleControl.ForceFloor
