module
public import Boundary.BalanceChain

/-!
# A one-sided chain rule for convex energies

A supporting test can be chosen separately at almost every time.
Its squared norm has an integrable majorant, and its pairing with
the flux is nonpositive. Backward increments then give energy decay.
Only the majorant and the flux enter the integrals, so the argument
does not require a measurable choice of tests.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.EnergyChain
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {S : ℝ} {A : ℝ → V} {E W : ℝ → ℝ}

omit [CompleteSpace V] in
/-- The primitive of the zero extension is constant past either endpoint. -/
private theorem clamped_primitive (hS : 0 ≤ S) (A : ℝ → V) (u : ℝ) :
    (∫ s in (0 : ℝ)..u, (Icc 0 S).indicator A s) =
      ∫ s in (0 : ℝ)..min (max u 0) S, A s := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu, intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_of_le (le_min hu hS), ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
      Icc_inter_Icc, sup_idem]
  · rw [max_eq_right hu, min_eq_left hS, intervalIntegral.integral_same,
      intervalIntegral.integral_of_ge hu, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, sup_eq_right.mpr hu,
      inf_eq_left.mpr hS]
    simp

/-- A nonpositive flux pairing with supporting tests implies energy decay. -/
theorem decreasing (hS : 0 ≤ S) (hE : ContinuousOn E (Icc 0 S))
    (hA : MemLp A 2 (volume.restrict (Icc 0 S))) (hW : IntegrableOn W (Icc 0 S))
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 S), ∃ g : V, ‖g‖^2 ≤ W t ∧ ⟪g,A t⟫_ℝ ≤ 0 ∧
      ∀ u ∈ Icc 0 S, 2 * ⟪g,(∫ s in (0 : ℝ)..u, A s) - (∫ s in (0 : ℝ)..t, A s)⟫_ℝ ≤
        E u - E t) : E S ≤ E 0 := by
  let c (t : ℝ) := min (max t 0) S
  have hc (t : ℝ) : c t ∈ Icc 0 S := ⟨le_min (le_max_right _ _) hS, min_le_right _ _⟩
  have he {t : ℝ} (ht : t ∈ Icc 0 S) : c t = t := by
    simp only [c, max_eq_left ht.1, min_eq_left ht.2]
  let B := (Icc 0 S).indicator A
  have hb : MemLp B 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr hA
  have hi : Integrable (fun s => ‖B s‖^2) :=
    (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  let q (t : ℝ) := (∫ s in (0 : ℝ)..t, ‖B s‖^2) - E (c t)
  have hq : Continuous q := (intervalIntegral.continuous_primitive
    (fun _ _ => hi.intervalIntegrable) 0).sub
    (hE.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hc)
  have hs : ∀ᵐ t ∂volume.restrict (Icc 0 S), ∃ g : V, ‖g‖^2 ≤ W t ∧ ⟪g,B t⟫_ℝ ≤ 0 ∧
      ∀ u, q u - q t ≤ support B (-1) g u - support B (-1) g t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hp] with t ht h
    obtain ⟨g, hg, hn, hu⟩ := h
    refine ⟨g, hg, by rwa [show B t = A t from indicator_of_mem ht A], ?_⟩
    intro u
    have hx := hu _ (hc u)
    rw [inner_sub_right] at hx
    have hy (r : ℝ) : (∫ s in (0 : ℝ)..r, B s) = ∫ s in (0 : ℝ)..c r, A s :=
      clamped_primitive hS A r
    simp only [q, support, hy, he ht]
    linarith only [hx]
  have hneg : ∀ᶠ h : ℝ in 𝓝[<] 0, h < 0 := self_mem_nhdsWithin
  have hm : (∫ t in (0 : ℝ)..S, ‖B t‖^2) ≤ q S - q 0 := by
    apply integrate_support (nhdsLT_le_nhdsNE 0) hS hq hi.integrableOn hW
    · filter_upwards [hneg] with h hh
      filter_upwards [hs] with t ht
      obtain ⟨g, hg, _, hu⟩ := ht
      exact (neg_le_neg hg).trans ((support_lower hb (.inr rfl) g t hh.ne).trans
        (mul_le_mul_of_nonpos_left (hu _) (inv_lt_zero.mpr hh).le))
    · filter_upwards [hs, ae_restrict_of_ae
        (LocallyIntegrable.ae_hasDerivAt_integral (hb.locallyIntegrable (by norm_num))),
        ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable)]
          with t ht hd hk
      obtain ⟨g, _, hn, hu⟩ := ht
      -- The affine correction fixes the derivative at the squared flux norm.
      refine ⟨fun u => support B (-1) g u + 2 * ⟪g,B t⟫_ℝ * u, ?_, ?_⟩
      · have hd' := (hasDerivAt_const t g).inner ℝ (hd 0)
        simp only [inner_zero_left, add_zero] at hd'
        apply (((hk 0).add (hd'.const_mul ((-1 : ℝ) * 2))).add
          ((hasDerivAt_id' t).const_mul (2 * ⟪g,B t⟫_ℝ))).congr_deriv
        ring
      · filter_upwards [hneg] with h hh
        apply mul_le_mul_of_nonpos_left _ (inv_lt_zero.mpr hh).le
        linarith only [hu (t+h), mul_nonneg_of_nonpos_of_nonpos hn hh.le]
  simp only [q, he (right_mem_Icc.mpr hS), he (left_mem_Icc.mpr hS),
    intervalIntegral.integral_same] at hm
  linarith only [hm]

end LocalizedBoundary.EnergyChain
