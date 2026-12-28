module
public import Boundary.ReferenceArc
public import Boundary.RestrictWall
public import Boundary.PathWindow

/-!
# Comparison windows from reference arcs

Translate the drift error to the part of the reference curve in use.
Its integral there is bounded by the full accumulated error. Shortening
the time interval also improves the lower bound for the tube radius.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter

theorem Sees.window {Ω : Set Plane} (ho : IsOpen Ω) {V : ℝ → Plane → Vec}
    {D : Drift Ω} {e : ℝ → ℝ} {C S T κ k η L q d : ℝ} {u₀ : Scalar Ω}
    {f : ℝ → Plane → ℝ} {x : Plane}
    (hs : Sees Ω V T u₀ f x k η L q) (hd : NearDrift D V e C S) (ht : T ≤ S)
    (hC : 0 ≤ C) (hq : 0 < q)
    (he : C * accumulated e T ≤ (Real.exp (-((3+L)*S))/2)*q)
    (hk : 2*κ ≤ ((Real.exp (-((3+L)*S))/2)*q)^2)
    (hw : d * κ ≤ (3/4)*((Real.exp (-((3+L)*S))/2)*q)^2) (hp : 0 < κ) :
    PathWindow D κ T u₀ f x k η d := by
  obtain ⟨a, z, ⟨ha, hat, hL, hz, ⟨v, hv, hv'⟩, hend⟩, hi, hb⟩ := hs
  let c (s : ℝ) := Real.exp (-((3+L)*s)) / 2
  have hrad : c S * q ≤ c (T-a) * q := by
    apply mul_le_mul_of_nonneg_right _ hq.le
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left ((sub_le_self T ha).trans ht) (by positivity)))
  have hrad₂ := pow_le_pow_left₀ (by unfold c; positivity : 0 ≤ c S * q) hrad 2
  have sub : Icc a T ⊆ Icc 0 S := Icc_subset_Icc ha ht
  have hm := shift_preserving (a := a) (b := T)
  have herr := hm.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset sub hd.2)
  have hmem := (hd.1.mono_measure (Measure.restrict_mono_set volume sub)).comp_measurePreserving hm
  have hbudget : (∫ t in (0 : ℝ)..T-a, C * e (a+t)) ≤ c (T-a) * q := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left,
      add_zero, add_sub_cancel]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hC) (he.trans hrad)
    unfold accumulated
    rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le (ha.trans hat)]
    have hsub : Ioc (0 : ℝ) T ⊆ Icc 0 S :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht)
    exact setIntegral_mono_set
      (IntegrableOn.mono_set (hd.1.integrable (by norm_num)) hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub (hd.2.mono fun _ h => h.1))
      (Eventually.of_forall (Ioc_subset_Ioc_left ha))
  refine ⟨a, L, q, z, v, fun t => C * e (a+t), ha, hat, hL, hq, hz, hv,
    hv'.mono (fun _ h => h.1), hmem.const_mul C,
    herr.mono (fun _ h => mul_nonneg hC h.1), hbudget, hk.trans hrad₂,
    (le_div_iff₀ hp).mpr (hw.trans (mul_le_mul_of_nonneg_left hrad₂ (by norm_num))),
    hend, ?_, hi, hb⟩
  filter_upwards [herr, hv'] with t ht' h
  obtain ⟨_, U, hU, hue⟩ := ht'
  refine ⟨U, hU, ?_⟩
  filter_upwards [hue, ae_restrict_mem ho.measurableSet] with y hy hyΩ
  exact (norm_sub_le_norm_sub_add_norm_sub (U y) (V (a+t) y) (v t)).trans
    ((add_le_add hy (h.2 y hyΩ)).trans_eq (add_comm _ _))

end LocalizedBoundary
