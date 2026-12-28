module
public import SingleControl.ConeHeat
public import SingleControl.ConeTails

/-! # Convergence through stationary heat intervals -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Kernel

variable {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
variable {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {t x M : ℝ} {u v : ι → ℝ}

/-- Stability of heat evolution at positive times under almost everywhere
convergence with a common exponential envelope. Both the observation
time and position may vary. -/
theorem response_limit (hm : ∀ n, Measurable (f n))
    (hb : ∀ n y, |f n y| ≤ M * exp (-|y|))
    (hf : ∀ᵐ y ∂volume, Tendsto (fun n => f n y) L (𝓝 (g y)))
    (ht : 0 < t) (hu : Tendsto u L (𝓝 t)) (hv : Tendsto v L (𝓝 x)) :
    Tendsto (fun n => response (f n) (u n) (v n)) L (𝓝 (response g t x)) := by
  have hlim : Tendsto (fun n => convolve (f n) (u n) (v n)) L (𝓝 (convolve g t x)) := by
    unfold convolve
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => M * exp (-|y|) * (C / radius (t/2))) ?_ ?_
      ((integrable_decay.const_mul M).mul_const _) ?_
    · exact Eventually.of_forall fun n => ((hm n).mul
        ((measurable_K _).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · filter_upwards [hu.eventually_const_lt (half_lt_self ht)] with n hn
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs,abs_mul]
      refine mul_le_mul (hb n y) ((K_bound _ _).trans ?_) (abs_nonneg _)
        ((abs_nonneg _).trans (hb n y))
      exact div_le_div_of_nonneg_left C_pos.le (radius_pos (half_pos ht))
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hn.le (by norm_num)))
    · filter_upwards [hf] with y hy
      have hr : Tendsto (fun n => radius (u n)) L (𝓝 (radius t)) := (hu.const_mul 2).sqrt
      exact hy.mul ((density_continuous.continuousAt.tendsto.comp
        ((hv.sub_const y).div hr (radius_pos ht).ne')).div hr (radius_pos ht).ne')
  rw [response_eq _ ht]
  apply hlim.congr'
  filter_upwards [hu.eventually_const_lt ht] with n hn
  exact (response_eq _ hn _).symm

omit [L.IsCountablyGenerated] in
theorem odd_limit
    (hf : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n => f n y) L (𝓝 (g y))) :
    ∀ᵐ y ∂volume, Tendsto (fun n => odd (f n) y) L (𝓝 (odd g y)) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at hf
  have hn : ∀ᵐ y ∂volume, -y ∈ Ioi (0:ℝ) →
      Tendsto (fun n => f n (-y)) L (𝓝 (g (-y))) := by
    apply ae_of_ae_map (f := Neg.neg) (μ := (volume : Measure ℝ))
      (p := fun y => y ∈ Ioi (0:ℝ) → Tendsto (fun n => f n y) L (𝓝 (g y)))
      measurable_neg.aemeasurable
    rwa [Measure.map_neg_eq_self]
  have hz : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hf,hn,hz] with y hy hn hz
  rcases lt_or_gt_of_ne hz with h|h
  · simpa only [odd,ite_eq_right h.not_ge] using (hn (neg_pos.mpr h)).neg
  · simpa only [odd,ite_eq_left h.le] using hy h


open SingleControl.Pulse

/-- Propagate a family of classical cells between two successive changes.
The moving datum need only converge almost everywhere. The conclusion
is stable under variation of the final observation location. -/
theorem stationary_limit {b : ι → ℝ → ℝ} {r : ℝ} {a l m : ι → ℝ}
    (c : ∀ i, Cell (b i) r) (hb : ∀ i, Shape (b i))
    (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 < l i) (he : ∀ i, a i + (l i)^2 ≤ 1)
    (hw : ∀ i, ∀ t ∈ Icc (a i) (a i+(l i)^2), b i t = 0)
    (hdec : ∀ i, ∀ y : ℝ, 0 ≤ y → |m i * (c i).H (a i) y| ≤ M * exp (-y))
    (hdata : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun i => m i * (c i).H (a i) y) L (𝓝 (g y)))
    (ht : 0 < t) (hu : Tendsto (fun i => (l i)^2) L (𝓝 t))
    (hv : Tendsto v L (𝓝 x)) (hv' : ∀ᶠ i in L, 0 ≤ v i) :
    Tendsto (fun i => m i * (c i).H (a i+(l i)^2) (v i)) L
      (𝓝 (response (odd g) t x)) := by
  let F i y := m i * (c i).H (a i) y
  have h₀ (i : ι) : F i 0 = 0 := by
    have h := le_add_of_nonneg_right (a := a i) (sq_nonneg (l i))
    simp only [F,(c i).wall _ ⟨ha i,h.trans (he i)⟩,
      hw i _ (left_mem_Icc.mpr h),mul_zero]
  have hm (i : ι) : Measurable (odd (F i)) :=
    (odd_continuous (continuous_const.mul ((c i).H_cont _)) (h₀ i)).measurable
  have ht' := response_limit hm (fun i => odd_decay (hdec i))
    (odd_limit (f := F) hdata) ht hu hv
  apply ht'.congr'
  filter_upwards [hv'] with i hi
  exact (stationary_cell (c i) (hb i) (m i) (ha i) (hl i) (he i) (hw i) _ hi).symm


/-- Local convergence up to the incoming side of the next cut, in precisely
the form used by `Change.restriction`. -/
theorem stationary_local {b : ι → ℝ → ℝ} {r : ℝ} {a l m : ι → ℝ}
    (c : ∀ i, Cell (b i) r) (hb : ∀ i, Shape (b i))
    (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 < l i) (he : ∀ i, a i + (l i)^2 ≤ 1)
    (hw : ∀ i, ∀ t ∈ Icc (a i) (a i+(l i)^2), b i t = 0)
    (hdec : ∀ i, ∀ y : ℝ, 0 ≤ y → |m i * (c i).H (a i) y| ≤ M * exp (-y))
    (hdata : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun i => m i * (c i).H (a i) y) L (𝓝 (g y)))
    (ht : 0 < t) (hu : Tendsto (fun i => (l i)^2) L (𝓝 t)) (hx : 0 < x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in L, ∀ y : ℝ, |y-x| < η →
      |m i * (c i).H (a i+(l i)^2) y - response (odd g) t x| ≤ ε := by
  let L' := L ×ˢ 𝓝 x
  have hp : Tendsto Prod.fst L' L := tendsto_fst
  have hq : Tendsto Prod.snd L' (𝓝 x) := tendsto_snd
  have hdata' : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun i : ι × ℝ => m i.1 * (c i.1).H (a i.1) y) L' (𝓝 (g y)) :=
    hdata.mono fun _ h => h.comp hp
  have ht' := stationary_limit (a := a ∘ Prod.fst) (l := l ∘ Prod.fst)
    (m := m ∘ Prod.fst) (fun i => c i.1) (fun i => hb i.1)
    (fun i => ha i.1) (fun i => hl i.1) (fun i => he i.1)
    (fun i => hw i.1) (fun i => hdec i.1) hdata' ht (hu.comp hp) hq
    ((hq.eventually_const_lt hx).mono fun _ h => h.le)
  obtain ⟨_,hi,_,hy,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp ht' ε hε)
  obtain ⟨η,hη,hsub⟩ := Metric.mem_nhds_iff.mp hy
  refine ⟨η,hη,?_⟩
  filter_upwards [hi] with i hi
  intro y hy
  have h' := h hi (hsub (show y ∈ Metric.ball x η by rwa [Metric.mem_ball,Real.dist_eq]))
  rw [Real.dist_eq] at h'
  exact h'.le


end Kernel
end SingleControl.Cone
