module
public import Boundary.Characteristics

/-!
# Scalar transport by a sequence of switches

The old and incoming particles occupy disjoint measurable sets. Remaining
points carry zero vorticity. We retain the set of original labels still in
the domain and the composition of the volume-preserving maps. This gives
an exact partition of the scalar, even for unbounded initial data in L².
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.Switched
open Set Filter MeasureTheory Spatial Characteristics

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w₀ : Vorticity Ω}
  {M d t S : ℝ} {a f : Plane → ℝ}

/-- One cycle, with K the surviving old labels and R the image of the
entering labels. The first component of back is the wall coordinate and
the second is the displacement at entry. -/
structure Stage (Ω : Set Plane) where
  F : Plane ≃ᵐ Plane
  area : MeasurePreserving F
  K : Set Plane
  old_meas : MeasurableSet K
  start : K ⊆ Ω
  finish : F '' K ⊆ Ω
  R : Set Plane
  new_meas : MeasurableSet R
  fresh : R ⊆ Ω
  separate : Disjoint (F '' K) R
  back : Plane → Plane
  back_meas : Measurable back

def value (c : Chart Ω Γ) (a : Plane → ℝ) (t : ℝ) (p : Plane) :=
  inletCurl c p.1 * a (t,p.2)

theorem value_meas (c : Chart Ω Γ) (ha : Continuous a) (t : ℝ) :
    Measurable (value c a t) :=
  (((inletCurl_smooth c).continuous.comp continuous_fst).mul
    (ha.comp (continuous_const.prodMk continuous_snd))).measurable

theorem value_bound (c : Chart Ω Γ) (ha : Continuous a)
    (hs : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t p, |value c a t p| ≤ M := by
  have hc : HasCompactSupport a :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport a)
      (hs.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous ha
  obtain ⟨F,hF⟩ := GatePair.trace_compact.exists_bound_of_continuous GatePair.trace_smooth.continuous
  have hb := (norm_nonneg _).trans (hB (0,0))
  have hf := (norm_nonneg _).trans (hF 0)
  have hl := c.L_pos
  refine ⟨F/c.L*B,by positivity,?_⟩
  intro t p
  rw [value,inletCurl,abs_mul,abs_div,abs_of_pos hl]
  exact mul_le_mul (div_le_div_of_nonneg_right (by simpa using hF p.1) hl.le)
    (by simpa using hB (t,p.2)) (abs_nonneg _) (by positivity)

namespace Stage

variable (g : Stage Ω)

def old : Set Plane := g.F '' g.K

omit spatialPair in
theorem old_measurable : MeasurableSet g.old :=
  g.F.measurableSet_image.mpr g.old_meas

def step (c : Chart Ω Γ) (a : Plane → ℝ) (t : ℝ) (f : Plane → ℝ) : Plane → ℝ :=
  g.old.indicator (f ∘ g.F.symm) + g.R.indicator (value c a t ∘ g.back)

theorem on_old (c : Chart Ω Γ) (a : Plane → ℝ) (t : ℝ) (f : Plane → ℝ)
    {z : Plane} (hz : z ∈ g.K) : g.step c a t f (g.F z) = f z := by
  have hm : g.F z ∈ g.old := mem_image_of_mem _ hz
  have hn : g.F z ∉ g.R := disjoint_left.mp g.separate hm
  simp [step,indicator_of_mem hm,indicator_of_notMem hn]

theorem on_new (c : Chart Ω Γ) (a : Plane → ℝ) (t : ℝ) (f : Plane → ℝ)
    {z : Plane} (hz : z ∈ g.R) : g.step c a t f z = value c a t (g.back z) := by
  have hn : z ∉ g.old := disjoint_right.mp g.separate hz
  simp [step,indicator_of_mem hz,indicator_of_notMem hn]

theorem measurable (c : Chart Ω Γ) (ha : Continuous a) (t : ℝ) (hf : Measurable f) :
    Measurable (g.step c a t f) :=
  ((hf.comp g.F.symm.measurable).indicator g.old_measurable).add
    (((value_meas c ha t).comp g.back_meas).indicator g.new_meas)

end Stage

/-- The full initial-to-current map T is defined also on labels which
have already left. Only its restriction to D carries initial vorticity. -/
def History (w₀ : Vorticity Ω) (M : ℝ) (f : Plane → ℝ) : Prop :=
  Measurable f ∧ ∃ (T : Plane ≃ᵐ Plane) (D : Set Plane),
    MeasurePreserving T ∧ MeasurableSet D ∧ D ⊆ Ω ∧ T '' D ⊆ Ω ∧
    (∀ z ∈ D, f (T z) = w₀ z) ∧ ∀ z ∈ Ω, z ∉ T '' D → |f z| ≤ M

omit spatialPair in
theorem History.start (hΩ : MeasurableSet Ω) (w₀ : Vorticity Ω) (M : ℝ) : History w₀ M w₀ := by
  refine ⟨(Lp.stronglyMeasurable w₀).measurable,MeasurableEquiv.refl _,Ω,
    MeasurePreserving.id _,hΩ,Subset.rfl,?_,fun _ _ => rfl,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hz
  · exact fun z hz hn => (hn ⟨z,hz,rfl⟩).elim

theorem History.advance (h : History w₀ M f) (g : Stage Ω)
    (ha : Continuous a) (hm : 0 ≤ M) (hb : ∀ p, |value c a t p| ≤ M) :
    History w₀ M (g.step c a t f) := by
  obtain ⟨hf,T,D,hT,hD,hd,hi,he,hl⟩ := h
  refine ⟨g.measurable c ha t hf,T.trans g.F,D ∩ T ⁻¹' g.K,g.area.comp hT,
    hD.inter (T.measurable g.old_meas),inter_subset_left.trans hd,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact g.finish (mem_image_of_mem g.F hz.2)
  · intro z hz
    exact (g.on_old c a t f hz.2).trans (he z hz.1)
  · intro z hz hn
    by_cases h₁ : z ∈ g.old
    · obtain ⟨x,hx,rfl⟩ := h₁
      rw [g.on_old c a t f hx]
      apply hl x (g.start hx)
      rintro ⟨y,hy,rfl⟩
      exact hn ⟨y,⟨hy,hx⟩,rfl⟩
    by_cases h₂ : z ∈ g.R
    · rw [g.on_new c a t f h₂]
      exact hb _
    simpa [Stage.step,indicator_of_notMem h₁,indicator_of_notMem h₂] using hm

omit spatialPair in
theorem History.mem [IsFiniteMeasure (volume.restrict Ω)] (hΩ : MeasurableSet Ω)
    (h : History w₀ M f) : MemLp f 2 (volume.restrict Ω) := by
  obtain ⟨hf,T,D,hT,hD,hd,hi,he,hl⟩ := h
  have hr := T.measurableSet_image.mpr hD
  have h₁ : MemLp ((T '' D).indicator f) 2 (volume.restrict Ω) := by
    rw [memLp_indicator_iff_restrict hr,Measure.restrict_restrict_of_subset hi]
    have hh := (hT.restrict_image_emb T.measurableEmbedding D).symm T
    have hw := (Lp.memLp w₀).mono_measure (Measure.restrict_mono hd le_rfl)
    refine (hw.comp_measurePreserving hh).ae_eq ?_
    filter_upwards [ae_restrict_mem hr] with z hz
    obtain ⟨x,hx,rfl⟩ := hz
    simp [he x hx]
  have h₂ : MemLp ((T '' D)ᶜ.indicator f) 2 (volume.restrict Ω) := by
    apply MemLp.of_bound (hf.indicator hr.compl).aestronglyMeasurable (max M 0)
    filter_upwards [ae_restrict_mem hΩ] with z hz
    rw [Real.norm_eq_abs]
    by_cases hm : z ∈ (T '' D)ᶜ
    · rw [indicator_of_mem hm]
      exact (hl z hz hm).trans (le_max_left _ _)
    rw [indicator_of_notMem hm,abs_zero]
    exact le_max_right _ _
  refine (h₁.add h₂).ae_eq (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ T '' D <;> simp [hz]

omit spatialPair in
theorem History.balance (h : History w₀ M f) {w : Vorticity Ω}
    (hΩ : MeasurableSet Ω) (hw : ⇑w =ᵐ[volume.restrict Ω] f) : ScalarBalance w₀ w M := by
  obtain ⟨_,T,D,hT,hD,hd,hi,he,hl⟩ := h
  refine ⟨D,T '' D,hd,T.measurableSet_image.mpr hD,?_,?_⟩
  · have hwf : (∫ z in T '' D, w z ^ 2 ∂volume.restrict Ω) =
        ∫ z in T '' D, f z ^ 2 ∂volume.restrict Ω := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hw] with z hz
      rw [hz]
    rw [hwf,Measure.restrict_restrict_of_subset hi,hT.setIntegral_image_emb T.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [he z hz]
  · filter_upwards [hw,ae_restrict_mem hΩ] with z hz hm
    rw [hz]
    exact hl z hm
