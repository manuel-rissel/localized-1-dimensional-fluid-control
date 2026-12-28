module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceDensity
public import ControlFoundations.EnergyLimit

/-!
# Convergence of the normalized forces in the reference equation

Passing to the unit torus contributes two factors of the period to the
ordinary-volume Sobolev norm. The resulting strong convergence supplies
a Cauchy estimate and one integral bound for the full sequence.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForceDensity

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalForcedReference
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {T : ℝ} {r : ℕ} {f : ℝ → L2}

private theorem bounds_of_convergence {X : Type*} [NormedAddCommGroup X]
    {g : ℕ → ℝ → X} {v : ℝ → X}
    (hg : ∀ n, MemLp (g n) 2 (volume.restrict (Icc 0 T)))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (h : Tendsto (fun n => ∫ s in Icc 0 T, ‖g n s - v s‖ ^ 2) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc 0 T, ‖g n s - g k s‖ ^ 2) < ε) ∧
    ∃ B : ℝ, ∀ n, (∫ s in Icc 0 T, ‖g n s‖ ^ 2) ≤ B := by
  have hlim : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hv.toLp v)) :=
    EnergyLimit.tendsto_toLp hg hv h le_rfl
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq _ (Real.sqrt_pos.mpr hε)
    refine ⟨N,fun n hn k hk => ?_⟩
    have h' := hN n hn k hk
    rw [dist_eq_norm,← MemLp.toLp_sub,← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt hε.le,EnergyLimit.norm_sq] at h'
    exact h'
  · obtain ⟨B,hB⟩ := (hlim.norm.pow 2).bddAbove_range
    refine ⟨B,fun n => ?_⟩
    rw [← EnergyLimit.norm_sq (hg n)]
    exact hB (mem_range_self n)

theorem hs_normalized (v : SmoothField) (z : SobolevObservations.H r) :
    hsNorm r (physical v - (show L2 from z.val)) =
      period ^ 2 * ‖realize r v - PeriodRealSobolev.normalize period_pos (r:ℝ) z‖ := by
  let R := PeriodRealSobolev.rescale period_pos (r:ℝ)
  let u := realize r v - PeriodRealSobolev.normalize period_pos (r:ℝ) z
  have he : (R u).val = physical v - (show L2 from z.val) := by
    unfold R u
    rw [map_sub,PeriodRealSobolev.rescale_normalize]
    exact congrArg (fun x : L2 => x - (show L2 from z.val)) (realization_realize r v)
  rw [← he,ForceBochner.norm_eq]
  unfold R
  rw [PeriodRealSobolev.norm_rescale,← mul_assoc,pow_two]

theorem normalized_bounds (hf : MemL2Hs r T f) (F : ℕ → Family)
    (hs : Tendsto (fun n => ∫ t in Icc 0 T, hsNorm r (physical (field (F n) t) - f t) ^ 2)
      atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc 0 T, ‖realize r (field (F n) s) - realize r (field (F k) s)‖ ^ 2) < ε) ∧
    ∃ B : ℝ, ∀ n, (∫ s in Icc 0 T, ‖realize r (field (F n) s)‖ ^ 2) ≤ B := by
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp hf
  let g := fun n t => realize r (field (F n) t)
  have hg : ∀ n, MemLp (g n) 2 (volume.restrict (Icc 0 T)) := by
    intro n
    have hc : Continuous (g n) := (field_contDiff (F n) r).continuous
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    exact (hc.norm.pow 2).integrableOn_Icc
  apply bounds_of_convergence hg
    (hv.continuousLinearMap_comp (PeriodRealSobolev.normalize period_pos (r:ℝ)))
  have h := hs.div_const ((period ^ 2)^2)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with n
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [← ht,hs_normalized,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 (pow_ne_zero 2 period_pos.ne'))]

/-- The same sequence provides energy convergence in the original
coordinates and uniform high-order force bounds in the unit coordinates. -/
theorem cauchy_sequence (hf : PrescribedForce r T f) :
    ∃ F : ℕ → Family,
      Tendsto (fun n => ∫ t in Icc 0 T,
        ‖physical (field (F n) t) - f t‖ ^ 2) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
        (∫ s in Icc 0 T, ‖realize (max 2 r - 1) (field (F n) s) -
          realize (max 2 r - 1) (field (F k) s)‖ ^ 2) < ε) ∧
      ∃ B : ℝ, ∀ n, (∫ s in Icc 0 T, ‖realize (max 2 r - 1) (field (F n) s)‖ ^ 2) ≤ B := by
  obtain ⟨F,_,hs,h⟩ := prescribed_sequence hf
  exact ⟨F,h,normalized_bounds hf.1 F hs⟩

end ControlFoundations.ForceDensity
