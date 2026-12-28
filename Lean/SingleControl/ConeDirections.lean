module
public import SingleControl.ConeIdeal
public import SingleControl.ConeFinite

/-! # The two rays and exact cone of half-line pulse directions -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace IdealCuts
open Transition

/-- Normalized law of mass on the created strip. -/
def law : Measure I :=
  (volume.withDensity (fun y : ℝ => ENNReal.ofReal (profile y / mass))).map
    (projIcc 0 1 zero_le_one)

theorem full_mass : (∫ y, profile y) = mass := by
  have he : (Ioc (0:ℝ) 1).indicator profile = profile := by
    funext y
    by_cases hy : y ∈ Ioc (0:ℝ) 1
    · exact indicator_of_mem hy _
    rw [indicator_of_notMem hy]
    by_cases h : y ≤ 0
    · exact (profile_left h).symm
    · exact (profile_right (le_of_not_gt fun h' => hy ⟨not_le.mp h,h'.le⟩)).symm
  calc
    _ = ∫ y, (Ioc (0:ℝ) 1).indicator profile y := by rw [he]
    _ = mass := by
      rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le zero_le_one]
      exact profile_mass

instance : IsProbabilityMeasure law := by
  refine ⟨?_⟩
  rw [law,Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ENNReal.toReal_eq_one_iff]
  rw [← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y => div_nonneg (profile_nonneg y) mass_pos.le)
    (profile_continuous.div_const mass).aestronglyMeasurable,
    integral_div,full_mass,div_self mass_pos.ne']

theorem law_integral {f : I → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂law) = ∫ x, profile x / mass * f (projIcc 0 1 zero_le_one x) := by
  rw [law,integral_map continuous_projIcc.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (profile_continuous.div_const mass).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (profile_nonneg _) mass_pos.le),smul_eq_mul]

variable {ρ D r : ℝ}

theorem profile_inside {x : ℝ} (h : profile x ≠ 0) : x ∈ Icc (0:ℝ) 1 :=
  ⟨le_of_not_gt fun hh => h (profile_left hh.le),
    le_of_not_gt fun hh => h (profile_right hh.le)⟩

/-- Recover the strip law by substituting its actual signed coordinate.
No approximation remains in this identity. -/
theorem normalize_strip (hp : 0 < ρ) (hd : 0 < D) (hr : 0 < r) (es : List ℝ) :
    (∫ y, W r (1/D) y * evolve (depth D ρ r es.length) 1
        (reflected D ρ r es) (y/ρ^es.length)) = r * mass * strip law D ρ r es := by
  let a := r * (1/D)
  have ha : 0 < a := by unfold a; positivity
  let F := evolve (depth D ρ r es.length) 1 (reflected D ρ r es)
  let G := fun y => W r (1/D) y * F (y/ρ^es.length)
  have h := Measure.integral_comp_mul_left G (-a)
  rw [abs_inv,abs_neg,abs_of_pos ha,smul_eq_mul] at h
  have he : (∫ y, G y) = a * ∫ x, G (-a * x) := by rw [h,mul_inv_cancel_left₀ ha.ne']
  change (∫ y, G y) = _
  rw [he,strip,law_integral (start_measurable D ρ r es),
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have harg : -(-a*x)/(r*(1/D)) = x := by
    change -(-a*x)/a = x
    rw [neg_mul,neg_neg,mul_div_cancel_left₀ _ ha.ne']
  dsimp only [G,W]
  rw [harg]
  by_cases h₀ : profile x = 0
  · simp [h₀]
  rw [projIcc_of_mem _ (profile_inside h₀)]
  have hz : -a*x/ρ^es.length = shift D ρ r es.length ⟨x,profile_inside h₀⟩ := by
    unfold shift a
    dsimp only
    field_simp
  rw [hz]
  change a * (profile x / (1/D) * F _) = r * mass * (profile x / mass * F _)
  have hm := mass_pos
  unfold a
  field_simp


theorem program (R : ℝ) : Ideal law R := by
  intro n k hk
  have hu : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hu] with ρ hρ hu
  change 0 < ρ at hρ
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
  refine ⟨result D ρ (cuts n k),result_script hρ hu D (cuts n k),?_⟩
  intro r _
  rcases le_or_gt r 0 with h|h
  · simp [result_zero D ρ (cuts n k) h,max_eq_right h]
  · have he : ∀ e ∈ cuts n k, |e| ≤ 1 := by
      intro e he
      simp only [cuts,List.mem_append,List.mem_replicate] at he
      rcases he with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
    rw [result_pairing hρ hu hD h _ he,normalize_strip hρ (zero_lt_one.trans_le hD) h,
      max_eq_left h.le]

end IdealCuts

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q w : α → ℝ} {R : ℝ}

/-- Theorem A.8 for the actual closed cone of pulse moments. The support
condition suffices on the bounded parameter range. -/
theorem ray (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R)
    {s : ℝ} (hs : |s| = 1) (F : ℝ → ℝ) (hc : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hsupp : tsupport F ⊆ Ioi 0) :
    Trace (boundary μ q w) q w (fun r => -s * F (s*r)) :=
  (IdealCuts.program R).short.ray hw hw₂ hq hR hb hs F hc hf hsupp

/-- Corollary A.9 for the actual closed cone of pulse moments. -/
theorem exact_cone (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) :
    (boundary μ q w).carrier =
      (pull μ hw hq) '' {H : Space (weighted μ q w) |
        ∀ᵐ r ∂weighted μ q w, r * H r ≤ 0 ∧ (r = 0 → H r = 0)} :=
  (IdealCuts.program R).short.identify hw hw₂ hq hR hb

/-- Scalar representation of each boundary direction, with both
equalities of functions explicitly interpreted almost everywhere. -/
theorem mem_iff (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) (u : Lp ℝ 2 μ) :
    u ∈ (boundary μ q w).carrier ↔
      ∃ H : Space (weighted μ q w),
        (∀ᵐ r ∂weighted μ q w, r * H r ≤ 0 ∧ (r = 0 → H r = 0)) ∧
        ⇑u =ᵐ[μ] fun x => w x * H (q x) := by
  rw [exact_cone hw hw₂ hq hR hb]
  constructor
  · rintro ⟨H,hH,rfl⟩
    exact ⟨H,hH,pull_ae hw hq H⟩
  · rintro ⟨H,hH,he⟩
    exact ⟨H,hH,Lp.ext ((pull_ae hw hq H).trans he.symm)⟩

end SingleControl.Cone
