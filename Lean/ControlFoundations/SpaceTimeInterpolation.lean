module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyConvergence
public import FlowAnalysis.FourierSobolevEnergy

/-!
# Strong convergence at the intermediate order on positive-time intervals

A low frequency cutoff trades an arbitrarily small part of the
integrated higher-order bound against a fixed multiple of the L² error.
This gives the Cauchy estimate required at a positive starting time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SpaceTimeInterpolation

open Set MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open PhysicalForcedReference TorusFourier FourierLeray FourierSobolevEnergy
open PhysicalSobolevLowering

attribute [local irreducible] TorusSobolev.HasOrder

theorem weight (m : ℕ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    x ^ m ≤ δ * x ^ (m+1) + (1 / δ) ^ m := by
  rcases le_total x (1 / δ) with h | h
  · exact (pow_le_pow_left₀ hx h m).trans (le_add_of_nonneg_left (by positivity))
  · have h' : 1 ≤ x * δ := (div_le_iff₀ hδ).mp h
    have hh := mul_le_mul_of_nonneg_left h' (pow_nonneg hx m)
    rw [mul_one,← mul_assoc,← pow_succ,mul_comm] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))

theorem interpolation (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (u : SmoothField) :
    ‖realize m u‖ ^ 2 ≤ δ * ‖realize (m+1) u‖ ^ 2 +
      (1/δ) ^ m * ‖(realize 0 u).val‖ ^ 2 := by
  let X := fourier (realize 0 u).val
  let Y (n : ℕ) := weighted (n:ℝ) (realize n u)
  have eq (n : ℕ) (k : Frequency) : ‖Y n k‖ ^ 2 =
      (1 + squaredFrequency k) ^ n * ‖X k‖ ^ 2 := by
    simp only [Y,X,weighted_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sobolevWeight_pos _ _),mul_pow,sobolevWeight_nat_sq,realize_underlying]
  have hi := (FourierTranspose.square_summable (Y (m+1))).mul_left δ
  have hl := (FourierTranspose.square_summable X).mul_left ((1/δ)^m)
  have h := (FourierTranspose.square_summable (Y m)).tsum_le_tsum
    (g := fun k => δ * ‖Y (m+1) k‖ ^ 2 + (1/δ)^m * ‖X k‖ ^ 2)
    (fun k => by
      rw [eq,eq,← mul_assoc,← add_mul]
      apply mul_le_mul_of_nonneg_right (weight m hδ _) (sq_nonneg _)
      rw [squaredFrequency_coordinates]
      positivity) (hi.add hl)
  rw [hi.tsum_add hl,tsum_mul_left,tsum_mul_left,
    ← FourierTranspose.norm_sq_eq_tsum,← FourierTranspose.norm_sq_eq_tsum,
    ← FourierTranspose.norm_sq_eq_tsum] at h
  unfold X at h
  rw [fourier.norm_map] at h
  exact h

theorem difference (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (u v : SmoothField) :
    ‖realize m u - realize m v‖ ^ 2 ≤
      δ * (2 * (‖realize (m+1) u‖ ^ 2 + ‖realize (m+1) v‖ ^ 2)) +
        (1/δ)^m * ‖realize 1 u - realize 1 v‖ ^ 2 := by
  have h := interpolation m hδ (u-v)
  rw [map_sub,map_sub] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hδ.le)
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    nlinarith only [sq_nonneg (‖realize (m+1) u‖ - ‖realize (m+1) v‖)]
  · rw [← map_sub]
    have hl := TorusSobolev.underlying_norm_le (Nat.cast_nonneg 1) (realize 1 (u-v))
    rw [realize_underlying] at hl ⊢
    exact pow_le_pow_left₀ (norm_nonneg _) hl 2

/-- On a positive-time slab the higher-order estimate is only an
integrated bound. The lower-order Cauchy property is global in time. -/
theorem cauchy (m : ℕ) {ν T a b B : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hB : 0 ≤ B)
    (v : ℕ → Reference ν T)
    (hh : ∀ n, (∫ s in Icc a T, ‖realize (m+1) ((v n).state s)‖ ^ 2) ≤ B)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc (0:ℝ) T, ‖realize 1 ((v n).state s) - realize 1 ((v k).state s)‖ ^ 2) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc a b, ‖realize m ((v n).state s) - realize m ((v k).state s)‖ ^ 2) < ε := by
  intro ε hε
  let δ := (ε / 2) / (4 * B + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : δ * (2 * (B+B)) < ε/2 := by
    have hp : 0 < 4 * B + 1 := by positivity
    calc
      _ < δ * (4 * B + 1) := mul_lt_mul_of_pos_left (by linarith) hd
      _ = ε/2 := div_mul_cancel₀ _ hp.ne'
  have hc : 0 < (1/δ)^m := by positivity
  obtain ⟨N,hN⟩ := hl _ (div_pos (half_pos hε) hc)
  refine ⟨N,fun n hn k hk => ?_⟩
  let H := fun j s => ‖realize (m+1) ((v j).state s)‖ ^ 2
  let L := fun i s => ‖realize i ((v n).state s) - realize i ((v k).state s)‖ ^ 2
  have hi (j) : IntegrableOn (H j) (Icc a T) :=
    ((((v j).state_continuousOn (m+1)).mono (Icc_subset_Icc_left ha)).norm.pow 2).integrableOn_compact
      isCompact_Icc
  have hj (i) : IntegrableOn (L i) (Icc 0 T) :=
    ((((v n).state_continuousOn i).sub ((v k).state_continuousOn i)).norm.pow 2).integrableOn_compact
      isCompact_Icc
  have hs (j) : (∫ s in Icc a b, H j s) ≤ B :=
    (setIntegral_mono_set (hi j) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ ht => Icc_subset_Icc_right hb ht)).trans (hh j)
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hs' : (1/δ)^m * (∫ s in Icc a b, L 1 s) < ε/2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc).mp ((setIntegral_mono_set (hj 1)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ ht => hsub ht)).trans_lt (hN n hn k hk))
  have I (j) := (hi j).mono_set (Icc_subset_Icc_right hb)
  have J := (hj 1).mono_set hsub
  apply lt_of_le_of_lt (setIntegral_mono_on ((hj m).mono_set hsub)
    ((((I n).add (I k)).const_mul 2 |>.const_mul δ).add (J.const_mul ((1/δ)^m)))
    measurableSet_Icc (fun s _ => difference m hd ((v n).state s) ((v k).state s)))
  rw [integral_add' (((I n).add (I k)).const_mul 2 |>.const_mul δ) (J.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add' (I n) (I k)]
  exact (add_lt_add ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (hs n) (hs k)) (by norm_num : (0:ℝ) ≤ 2))
    hd.le).trans_lt hsmall) hs').trans_eq (add_halves _)

end ControlFoundations.SpaceTimeInterpolation
