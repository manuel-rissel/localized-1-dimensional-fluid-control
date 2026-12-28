module
public import SingleControl.MotionUniqueBalance
public import SingleControl.MotionUniquePower
public import Boundary.TransportStability

/-! # Uniqueness for physical wall motions, including rough initial data -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
open Planar.ArcControl
open scoped ContDiff
variable {c : Arcs Ω Γ} {p : Densities c} {φ α : ℝ → ℝ} {F G : ℝ → H Ω}
  {x : H Ω} {s b t : ℝ}

private theorem zero_growth {a f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (ha : IntegrableOn a (Icc 0 T)) (ha₀ : ∀ r, 0 ≤ a r) (hf₀ : f 0 = 0)
    (hb : ∀ b ∈ Icc 0 T, ∀ s ∈ Ioo 0 b, f b - f s ≤ ∫ r in s..b, a r * f r)
    (ht : t ∈ Icc 0 T) : f t ≤ 0 := by
  have h (b : ℝ) (hb' : b ∈ Icc 0 T) : f b ≤ 0 + ∫ r in (0:ℝ)..b, a r * f r := by
    rcases hb'.1.eq_or_lt with h|h
    · simp [← h,hf₀]
    have hi : IntegrableOn (fun r => a r * f r) (uIcc 0 b) := by
      rw [uIcc_of_le h.le]
      exact (ha.mul_continuousOn hf isCompact_Icc).mono_set (Icc_subset_Icc_right hb'.2)
    have hc := intervalIntegral.continuousOn_primitive_interval_left hi
    rw [uIcc_of_le h.le] at hc
    have hl : ContinuousOn f (Icc 0 b) := hf.mono (Icc_subset_Icc_right hb'.2)
    have he : 0 ∈ closure (Ioo 0 b) := (closure_Ioo h.ne).symm ▸ left_mem_Icc.mpr h.le
    have hw := le_on_closure (s := Ioo 0 b) (f := fun s => f b - f s)
      (g := fun s => ∫ r in s..b, a r * f r) (hb b hb')
      (by rw [closure_Ioo h.ne]; exact continuousOn_const.sub hl)
      (by rw [closure_Ioo h.ne]; exact hc) he
    simpa only [hf₀,sub_zero,zero_add] using hw
  simpa only [mul_zero] using gronwall_majorant hf ha (Eventually.of_forall ha₀) h t ht

theorem motion_unique (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (m n : Wall.Motion p φ ν T F α) (he : m.U 0 = n.U 0) :
    EqOn m.U n.U (Icc 0 T) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨C,hC⟩ := Wall.Kinetic.scalar_lady dom
  obtain ⟨P,hp⟩ := m.transport dom
  obtain ⟨Q,hq⟩ := n.transport dom
  have hpow := m.kinetic_power n dom hν l hC hp hq
  have hc : ContinuousOn (fun t => ‖m.U t - n.U t‖^2) (Icc 0 T) :=
    (m.continuous.sub n.continuous).norm.pow 2
  intro t ht
  have h : ‖m.U t - n.U t‖^2 ≤ 0 := by
    refine zero_growth (f := fun t => ‖m.U t - n.U t‖^2) hc (m.growth_integrable C K)
      (fun _ => by unfold Wall.Motion.growth; positivity) (by simp [he]) ?_ ht
    intro b hb s hs
    have hsb : s < b := hs.2
    have hsub : Icc s b ⊆ Icc 0 T := Icc_subset_Icc hs.1.le hb.2
    rw [m.kinetic_balance n dom hp hq hf hs.1 (hsb.trans_le hb.2) ⟨hsb.le,hb.2⟩,
      intervalIntegral.integral_of_le hsb.le,intervalIntegral.integral_of_le hsb.le,
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
    have hu : ContinuousOn (fun t => turnField Ω (m.U t - n.U t)) (Icc s b) :=
      ((turnField Ω).continuous.comp_continuousOn (m.continuous.sub n.continuous)).mono hsub
    have hμ := (m.diff_flux_memLp n hp hq hf hs.1 hb.2).integrable (by norm_num)
    have hi : IntegrableOn (fun r => ⟪turnField Ω (m.U r - n.U r),
        m.totalFlux P r - n.totalFlux Q r⟫_ℝ) (Icc s b) :=
      (IntegrableOn.mul_continuousOn hμ.norm hu.norm isCompact_Icc).mono'
        ((hu.aestronglyMeasurable measurableSet_Icc).inner hμ.aestronglyMeasurable)
        (Eventually.of_forall fun t => (norm_inner_le_norm _ _).trans_eq (mul_comm _ _))
    refine integral_mono_ae (hi.const_mul _)
      (((m.growth_integrable C K).mul_continuousOn hc isCompact_Icc).mono_set hsub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hb.2)
      (Wall.Motion.restrict_positive hpow hs.1)] with t ht
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos hν).le (sq_nonneg _))).trans ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [h]))

end SingleControl.ForceFloor
