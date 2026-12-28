module

public import SingleControl.PulseVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cancellation of the signed train against functions of bounded variation

Each slot is centered independently at the left endpoint. The sum of
the errors is controlled by the largest slot mass times the full variation.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory

variable {T Δ V B : ℝ} {s : Slot} {u g : ℝ → ℝ}

theorem slot_zero (s : Slot) {t : ℝ} (ht : t ∉ s.window) : s.signal t = 0 :=
  by_contra fun h => ht (s.support (subset_tsupport _ h))

theorem bound_nn (s : Slot) : 0 ≤ s.bound :=
  mul_nonneg (mul_nonneg (abs_nonneg _) s.pos.le) (mass_nonneg _)

theorem slot_restrict (hs : Flux.times s.stop s.r ⊆ Icc 0 T) (u : ℝ → ℝ) :
    (∫ t in Icc 0 T, s.signal t * u t) =
      ∫ t in Flux.times s.stop s.r, s.signal t * u t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc 0 T) (fun t ht => by
      rw [slot_zero s (fun h => ht (hs (Ioo_subset_Icc_self h))),zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Flux.times s.stop s.r) (fun t ht => by
      rw [slot_zero s (fun h => ht (Ioo_subset_Icc_self h)),zero_mul])]

theorem slot_abs (hs : Flux.times s.stop s.r ⊆ Icc 0 T) :
    (∫ t in Icc 0 T, ‖s.signal t‖) = s.bound := by
  rw [← Flux.integral_signal s,
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc 0 T) (fun t ht => by
      rw [slot_zero s (fun h => ht (hs (Ioo_subset_Icc_self h))),norm_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Flux.times s.stop s.r) (fun t ht => by
      rw [slot_zero s (fun h => ht (Ioo_subset_Icc_self h)),norm_zero])]

theorem slot_signed (hs : Flux.times s.stop s.r ⊆ Icc 0 T) :
    (∫ t in Icc 0 T, s.signal t) = 0 := by
  have h := slot_restrict hs (fun _ => 1)
  simp only [mul_one,Flux.times,integral_Icc_eq_integral_Ioc] at h
  rw [integral_Icc_eq_integral_Ioc,h,
    ← intervalIntegral.integral_of_le (sub_le_self _ (sq_nonneg s.r)),s.integral_zero]

theorem slot_control (hs : Flux.times s.stop s.r ⊆ Icc 0 T)
    (hi : IntegrableOn (fun t => s.signal t * u t) (Icc 0 T))
    (hv : Controls T u g) :
    |∫ t in Icc 0 T, s.signal t * u t| ≤ s.bound * (g s.stop - g (s.stop - s.r^2)) := by
  let x := s.stop - s.r^2
  have hk : Integrable s.signal (volume.restrict (Icc 0 T)) :=
    s.smooth.continuous.integrableOn_Icc
  have he : (∫ t in Icc 0 T, s.signal t * u t) =
      ∫ t in Icc 0 T, s.signal t * u t - s.signal t * u x := by
    rw [integral_sub hi (hk.mul_const _),integral_mul_const,slot_signed hs,zero_mul,sub_zero]
  rw [he,← Real.norm_eq_abs,← slot_abs hs,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hk.norm.mul_const _)
  apply Eventually.of_forall
  intro t
  rw [← mul_sub,norm_mul]
  by_cases ht : t ∈ s.window
  · have hm := hs (Ioo_subset_Icc_self ht)
    have hx := hs (left_mem_Icc.mpr (sub_le_self _ (sq_nonneg s.r)))
    have hy := hs (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg s.r)))
    rw [Real.norm_eq_abs (u t - u x)]
    exact mul_le_mul_of_nonneg_left ((hv x t hx.1 ht.1.le hm.2).trans
      (sub_le_sub (hv.mono hm hy ht.2.le) le_rfl)) (norm_nonneg _)
  · rw [slot_zero s ht,norm_zero,zero_mul,zero_mul]

variable {ι : Type*} [Fintype ι] {p : ι → Slot}

theorem cancel_variation (ht : 0 ≤ T) (hp : Packed T Δ p)
    (hi : ∀ i, IntegrableOn (fun t => (p i).signal t * u t) (Icc 0 T))
    (hB : 0 ≤ B) (hb : ∀ i, (p i).bound ≤ B)
    (hv : Variation T V u) :
    |∫ t in Icc 0 T, train p t * u t| ≤ B * V := by
  obtain ⟨g,hg,hv⟩ := hv
  simp only [train,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((slot_variation hp hg.mono ht).trans hv) hB)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := sub_le_self (p i).stop (sq_nonneg (p i).r)
  have hn := hg.mono (slot_in_time hp i (left_mem_Icc.mpr h))
    (slot_in_time hp i (right_mem_Icc.mpr h)) h
  exact (slot_control (slot_in_time hp i) (hi i) hg).trans
    (mul_le_mul_of_nonneg_right (hb i) (sub_nonneg.mpr hn))

end SingleControl.Pulse.Cartesian
