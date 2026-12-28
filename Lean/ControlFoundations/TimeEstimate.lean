module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.IntegrableCoefficientGronwall
public import FlowAnalysis.FiniteSwitchGronwall

/-!
# A stability estimate up to a first crossing

The energy estimate for the difference of two trajectories is needed
only while this difference has norm at most one. The integral of the
forcing error controls the energy up to a possible first crossing.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TimeEstimate

open Set Filter MeasureTheory FlowAnalysis
open scoped Topology

private theorem endpoint_le (S : Finset ℝ) {f G : ℝ → ℝ} {b C : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hf : Continuous f) (hf₀ : f 0 = 0)
    (hi : IntegrableOn G (Icc 0 b)) (hn : ∀ t, 0 ≤ G t)
    (hc : ∀ t ∈ Ioo 0 b, t ∉ S → ContinuousAt G t)
    (hd : ∀ t ∈ Ioo 0 b, t ∉ S →
      ∃ r, HasDerivAt f r t ∧ r ≤ C * f t + G t) :
    f b ≤ Real.exp (C*b) * (∫ t in Icc 0 b, G t) := by
  let P : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, G s
  have hPc : ContinuousOn P (Icc 0 b) := by
    have hAu : IntegrableOn G (uIcc 0 b) volume := by
      rwa [uIcc_of_le hb]
    have h := intervalIntegral.continuousOn_primitive_interval
      (f := G) (a := 0) (b := b) (μ := volume) hAu
    rw [uIcc_of_le hb] at h
    exact h
  have hPd : ∀ t ∈ Ioo 0 b, t ∉ S → HasDerivAt P (G t) t := by
    intro t ht hs
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
        (hi.mono_set (Icc_subset_Icc le_rfl ht.2.le))
    · exact ⟨Icc 0 b, Icc_mem_nhds ht.1 ht.2, hi.aestronglyMeasurable⟩
    · exact hc t ht hs
  have hP : ∀ t, 0 ≤ t → P t = ∫ s in Icc 0 t, G s := by
    intro t ht
    unfold P
    rw [intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]
  let F := fun t => f t + (P b - P t)
  have hF : ContinuousOn F (Icc 0 b) :=
    hf.continuousOn.add (continuousOn_const.sub hPc)
  have h := FiniteSwitchGronwall.endpoint_le_exp_mul (f' := fun t => deriv f t - G t)
    (C := C) S hb hF (by
      intro t ht hs
      obtain ⟨r,hr,_⟩ := hd t ht hs
      rw [hr.deriv]
      exact hr.add ((hPd t ht hs).const_sub _)) (by
      intro t ht hs
      have hp : P t ≤ P b := by
        rw [hP t ht.1.le,hP b hb]
        exact setIntegral_mono_set hi (Eventually.of_forall hn)
          (Eventually.of_forall (Icc_subset_Icc le_rfl ht.2.le))
      obtain ⟨r,hr,hr'⟩ := hd t ht hs
      rw [hr.deriv]
      exact (sub_le_iff_le_add.mpr hr').trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sub_nonneg.mpr hp)) hC))
  have hp₀ : P 0 = 0 := intervalIntegral.integral_same
  simpa only [F, hf₀, hp₀, sub_self, add_zero, sub_zero, zero_add, hP b hb] using h

/-- An integrated error below the chosen threshold prevents any crossing.
The energy need not be differentiable at the finitely many switches. -/
theorem below (S : Finset ℝ) {f G : ℝ → ℝ} {T C δ : ℝ} (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hδ' : δ ≤ 1) (hf : Continuous f) (hf₀ : f 0 = 0)
    (hi : IntegrableOn G (Icc 0 T)) (hn : ∀ t, 0 ≤ G t)
    (hc : ∀ t ∈ Ioo 0 T, t ∉ S → ContinuousAt G t)
    (hd : ∀ t ∈ Ioo 0 T, t ∉ S → f t ≤ 1 →
      ∃ r, HasDerivAt f r t ∧ r ≤ C * f t + G t)
    (hsmall : Real.exp (C*T) * (∫ t in Icc 0 T, G t) < δ) : f T < δ := by
  by_contra! hbad
  let K := Icc 0 T ∩ {t | δ ≤ f t}
  have hcompact : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const hf)
  obtain ⟨b,hb,hmin⟩ := hcompact.exists_isLeast (show K.Nonempty from ⟨T,⟨hT,le_rfl⟩,hbad⟩)
  have hb' : 0 ≤ b ∧ b ≤ T := hb.1
  have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc le_rfl hb'.2
  have hs : Ioo 0 b ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hb'.2
  have h := endpoint_le S hb'.1 hC hf hf₀ (hi.mono_set hsub) hn
    (fun t ht => hc t (hs ht)) (by
      intro t ht ht'
      apply hd t (hs ht) ht'
      by_contra! h
      exact not_le.mpr ht.2 (hmin ⟨Ioo_subset_Icc_self (hs ht), hδ'.trans h.le⟩))
  apply not_lt_of_ge (show δ ≤ f b from hb.2)
  refine lt_of_le_of_lt (h.trans ?_) hsmall
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb'.2 hC))
    (setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall hsub))
    (integral_nonneg hn) (Real.exp_pos _).le

end ControlFoundations.TimeEstimate
