module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ReferenceStability
public import ControlFoundations.SmoothFamilyPulse

/-!
# Compact uniformity for the high bounds of singular returns

The principal Euler velocity bounds the scaled high norms independently
of the initial velocity. The duration threshold can depend on that
velocity. Comparison on shorter subintervals promotes a pointwise bound
to one common bound over a compact parameter family.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PairedUniform

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open PhysicalForcedReference ReferenceStability
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {K A : Type*} [PseudoMetricSpace A] {ν : ℝ} {amp : K → A}

theorem force_error (m : ℕ) (R : K → (δ : ℝ) → Reference ν δ)
    (hforce : ∃ C : ℝ, 0 ≤ C ∧ ∀ p q δ, 0 < δ → ∀ t ∈ Icc 0 δ,
      δ * ‖realize m (field (R p δ).force t) - realize m (field (R q δ).force t)‖ ≤
        C * dist (amp p) (amp q)) :
    ∃ C > 0, ∀ p q δ, 0 < δ →
      (∫ t in Icc 0 δ, forceError m (R p δ) (R q δ) t) ≤ C * dist (amp p) (amp q) := by
  obtain ⟨C,hC,hbound⟩ := hforce
  refine ⟨C+1,by positivity,?_⟩
  intro p q δ hδ
  have hb : ∀ t ∈ Icc 0 δ,
      forceError m (R p δ) (R q δ) t ≤ C * dist (amp p) (amp q) / δ := by
    intro t ht
    rw [forceError,map_sub,le_div_iff₀ hδ,mul_comm]
    exact hbound p q δ hδ t ht
  have hi := (forceError_continuous m (R p δ) (R q δ)).integrableOn_Icc
    (a := 0) (b := δ) (μ := volume)
  have h := setIntegral_mono_on hi
    (integrableOn_const (C := C * dist (amp p) (amp q) / δ) isCompact_Icc.measure_ne_top)
    measurableSet_Icc hb
  rw [setIntegral_const,Real.volume_real_Icc_of_le hδ.le,sub_zero,smul_eq_mul,
    mul_div_cancel₀ _ hδ.ne'] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

private theorem stable_all (hν : 0 < ν) (m : ℕ) (hm : 4 ≤ m) (B : ℝ) :
    ∃ η > 0, ∀ δ M : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ M → M*δ ≤ B →
      ∀ U V : Reference ν δ, U.state 0 = V.state 0 →
      (∀ t ∈ Icc 0 δ, ‖realize (m+3) (V.state t)‖ ≤ M) →
      (∫ t in Icc 0 δ, forceError m U V t) < η →
      ∀ t ∈ Icc 0 δ, ‖realize m (U.state t) - realize m (V.state t)‖ < 1 := by
  obtain ⟨η,hη,hs⟩ := stable m hm hν.le (B := B) (τ := 1) zero_lt_one
  refine ⟨η,hη,?_⟩
  intro δ M _ hδ₁ hM hB U V h₀ hb he t ht
  rcases ht.1.eq_or_lt with heq | ht'
  · rw [← heq,h₀,sub_self,norm_zero]
    exact zero_lt_one
  have hi := (forceError_continuous m U V).integrableOn_Icc (a := 0) (b := δ) (μ := volume)
  have he' : (∫ s in Icc 0 t, forceError m U V s) < η :=
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (Icc_subset_Icc_right ht.2))).trans_lt he
  exact hs ht' (ht.2.trans hδ₁) hM ((mul_le_mul_of_nonneg_left ht.2 hM).trans hB)
    (U.restrict t ht.2) (V.restrict t ht.2)
    (fun s hs' => hb s ⟨hs'.1,hs'.2.trans ht.2⟩)
    (by change ‖realize m (U.state 0) - realize m (V.state 0)‖ < η
        rwa [h₀,sub_self,norm_zero]) he'

variable [TopologicalSpace K] [CompactSpace K]

theorem high (hν : 0 < ν) (m : ℕ) (hm : 4 ≤ m)
    (R : K → (δ : ℝ) → Reference ν δ) (B : ℝ) (hB : 0 ≤ B)
    (hinit : ∀ p q δ, (R p δ).state 0 = (R q δ).state 0)
    (hhigh : ∀ p, ∀ᶠ δ in 𝓝[>] 0, ∀ t ∈ Icc 0 δ, δ * ‖realize (m+3) ((R p δ).state t)‖ ≤ B)
    (hforce : ∃ C > 0, ∀ p q δ, 0 < δ →
      (∫ t in Icc 0 δ, forceError m (R p δ) (R q δ) t) ≤ C * dist (amp p) (amp q))
    (hamp : Continuous amp) :
    ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∀ p, ∀ t ∈ Icc 0 δ,
      δ * ‖realize m ((R p δ).state t)‖ ≤ B+1 := by
  obtain ⟨C,hC,hbound⟩ := hforce
  obtain ⟨η,hη,hs⟩ := stable_all hν m hm B
  choose r hr hlocal using fun p => mem_nhdsGT_iff_exists_Ioo_subset.mp (hhigh p)
  obtain ⟨ρ,hρ,hcover⟩ := SmoothFamily.common_radius ⟨amp,hamp⟩ r hr (div_pos hη hC)
  refine ⟨min ρ 1,lt_min hρ zero_lt_one,?_⟩
  intro δ hδ hδ' p t ht
  have hδ₁ : δ ≤ 1 := hδ'.le.trans (min_le_right _ _)
  obtain ⟨q,hq,hpq⟩ := hcover p
  have hq' : δ < r q := ((hδ'.trans_le (min_le_left _ _)).trans hq).trans (half_lt_self (hr q))
  have hh : ∀ s ∈ Icc 0 δ, δ * ‖realize (m+3) ((R q δ).state s)‖ ≤ B :=
    hlocal q ⟨hδ,hq'⟩
  have hM : ∀ s ∈ Icc 0 δ, ‖realize (m+3) ((R q δ).state s)‖ ≤ B/δ :=
    fun s hs' => (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact hh s hs')
  have hpq' : dist (amp p) (amp q) < η/C := hpq.trans_le (min_le_right _ _)
  have hclose := hs δ (B/δ) hδ hδ₁ (div_nonneg hB hδ.le)
    (div_mul_cancel₀ B hδ.ne').le (R p δ) (R q δ) (hinit _ _ _) hM
    ((hbound p q δ hδ).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hpq')) t ht
  have hqnorm := PhysicalFreeBounds.realize_norm_mono (show m ≤ m+3 by omega) ((R q δ).state t)
  have hpnorm := (norm_le_norm_sub_add (realize m ((R p δ).state t)) _).trans
    (add_le_add hclose.le hqnorm)
  refine (mul_le_mul_of_nonneg_left hpnorm hδ.le).trans ?_
  rw [mul_add,mul_one,add_comm]
  exact add_le_add (hh t ht) hδ₁

end ControlFoundations.PairedUniform
