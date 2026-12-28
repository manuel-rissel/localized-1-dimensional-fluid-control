module
public import SingleControl.ResetEvolutionAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Time derivatives in the negative Sobolev norm on a reset mesh -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {A D : ℝ → H Ω} {R C : ℝ}

/-- Derivative of the vorticity in the Poisson-gradient representation
of the negative Sobolev space. The almost-everywhere derivative excludes
the jumps at division times. -/
structure PiecewiseDerivative (B : Scalar Ω →L[ℝ] H Ω) (b : ℝ) (z : ℝ → Scalar Ω)
    (D : ℝ → H Ω) : Prop where
  mem : MemLp D 2 (volume.restrict (Ioo 0 b))
  has : ∀ᵐ t ∂volume.restrict (Ioo 0 b), HasDerivAt (fun s => B (z s)) (D t) t

theorem projected_increment (dom : Domain Ω Γ) (hB : Poisson B)
    [CompleteSpace (gradientSpace Ω)] (hw : WeakFlux b z A) (ht : t ∈ Icc 0 b) :
    (gradientSpace Ω).starProjection (-(∫ r in (0:ℝ)..t, A r)) = B (z t - z 0) := by
  obtain ⟨ψ,hp⟩ := hB (z t - z 0)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp.graph.mem_gradientSpace
  intro w hw'
  obtain ⟨u,hu⟩ := primitive_of_gradient dom.isOpen dom.bounded ⟨w,hw'⟩
  change DirichletGraph u w at hu
  rw [real_inner_comm,inner_sub_right,inner_neg_right,hu.energy_test hp,hw.graph hu ht,sub_self]

theorem weak_derivative (dom : Domain Ω Γ) (hB : Poisson B) (hb : 0 < b)
    (hw : WeakFlux b z A) (ha : MemLp A 2 (volume.restrict (Icc 0 b))) :
    ∃ D, PiecewiseDerivative B b z D ∧ cost D 0 b ≤ cost A 0 b := by
  have : IsClosed (gradientSpace Ω : Set (H Ω)) :=
    (testGrad Ω).range.isClosed_topologicalClosure
  have : CompleteSpace (gradientSpace Ω) := IsClosed.completeSpace_coe
  let P := (gradientSpace Ω).starProjection
  have hm := ha.mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)
  have hd := P.comp_memLp' hm.neg
  refine ⟨P ∘ (-A),⟨hd,?_⟩,?_⟩
  · have hi : IntervalIntegrable A volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr (ha.integrable (by norm_num))
    have he := hi.ae_hasDerivAt_integral
    rw [uIcc_of_le hb.le] at he
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioo] with t h ht
    have h' := h (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hb.le)
    refine ((P.hasFDerivAt.comp_hasDerivAt t h'.neg).add_const (B (z 0))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    change B (z s) = (gradientSpace Ω).starProjection (-(∫ r in (0:ℝ)..s, A r)) + B (z 0)
    rw [projected_increment dom hB hw (Ioo_subset_Icc_self hs),map_sub,sub_add_cancel]
  · refine integral_mono_ae (hd.integrable_norm_pow (p := 2) (by norm_num))
      (hm.integrable_norm_pow (p := 2) (by norm_num)) (Eventually.of_forall fun t => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((gradientSpace Ω).norm_starProjection_apply_le (-(A t))).trans_eq (norm_neg _)) 2

theorem PiecewiseDerivative.integrable (h : PiecewiseDerivative B b z D) :
    Integrable (fun t => ‖D t‖^2) (volume.restrict (Ioo 0 b)) :=
  h.mem.integrable_norm_pow (by norm_num)

theorem PiecewiseDerivative.join {u : ℝ → Scalar Ω} {E : ℝ → H Ω}
    (hb : 0 ≤ b) (hd : 0 ≤ δ) (h : PiecewiseDerivative B b z D)
    (h' : PiecewiseDerivative B δ u E) :
    PiecewiseDerivative B (b+δ) (stitch b z u) (stitch b D E) := by
  constructor
  · have hm : AEStronglyMeasurable (stitch b D E) (volume.restrict (Ioo 0 (b+δ))) := by
      rw [Free.split_measure hb (le_add_of_nonneg_right hd)]
      exact (h.mem.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioo
        fun _ ht => (stitch_left D E ht.2.le).symm)).add_measure
        ((h'.mem.comp_measurePreserving (translate_measure b δ)).aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht => (stitch_right D E ht.1).symm))
    exact (memLp_two_iff_integrable_sq_norm hm).mpr (stitch_integrable hb hd h.integrable h'.integrable)
  · rw [Free.split_measure hb (le_add_of_nonneg_right hd),ae_add_measure_iff]
    constructor
    · filter_upwards [h.has,ae_restrict_mem measurableSet_Ioo] with t he ht
      rw [stitch_left _ _ ht.2.le]
      apply he.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ht.2] with s hs
      rw [stitch_left _ _ (le_of_lt hs)]
    · filter_upwards [(translate_measure b δ).quasiMeasurePreserving.ae h'.has,
        ae_restrict_mem measurableSet_Ioo] with t he ht
      rw [stitch_right _ _ ht.1]
      apply (he.comp_sub_const t b).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      rw [stitch_right _ _ hs]

theorem Step.negative_derivative (p : Step ν δ F q) (dom : Domain Ω Γ)
    (hd : 0 < δ) (hB : Poisson B) (hf : MemLp F 2 (volume.restrict (Icc 0 δ)))
    (hq : ‖q‖^2 + ν⁻¹ * cost F 0 δ ≤ R) (hc : FluxEstimate Ω ν R C) :
    ∃ D, PiecewiseDerivative B δ p.path.z D ∧
      cost D 0 δ ≤ C * (δ + cost p.path.G 0 δ + cost F 0 δ) := by
  obtain ⟨D,hD,h⟩ := weak_derivative dom hB hd p.path.equation p.path.flux
  exact ⟨D,hD,h.trans (hc p hf hd hq)⟩

theorem Mesh.negative_derivative (h : Mesh ν δ F q e B b z G V) (dom : Domain Ω Γ)
    (hν : 0 < ν) (hd : 0 < δ) (hB : Poisson B)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hq : ‖q‖^2 + ν⁻¹ * cost F 0 b ≤ R) (hc : FluxEstimate Ω ν R C) :
    ∃ D, PiecewiseDerivative B b z D ∧ cost D 0 b ≤ C * (b + cost G 0 b + cost F 0 b) := by
  induction h with
  | first p => exact p.negative_derivative dom hd hB hf hq hc
  | @next b z G V prior p ih =>
    have hb := hd.le.trans (prior.length hd)
    have h' := hf.mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_right (le_add_of_nonneg_right hd.le)))
    obtain ⟨hprior,hp⟩ := prior.local_budget dom hν hd hB hf hq
    obtain ⟨D,hD,hD'⟩ := ih h' hprior
    obtain ⟨E,hE,hE'⟩ := p.negative_derivative dom hd hB (shift_mem hb hd.le hf) hp hc
    refine ⟨_,hD.join hb hd.le hE,?_⟩
    have hi : Integrable (fun t => ‖p.path.G t‖^2) (volume.restrict (Ioo 0 δ)) :=
      (p.path.dissipation.mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)).integrable_norm_pow
        (by norm_num)
    rw [stitch_cost hb hd.le hD.integrable hE.integrable,
      stitch_cost hb hd.le (prior.compare hd hB).energy hi,
      cost_add hb (le_add_of_nonneg_right hd.le) hf]
    rw [cost_shift F b hd.le,add_zero] at hE'
    linarith only [hD',hE']

theorem Mesh.enstrophy (h : Mesh ν δ F q e B b z G V) (dom : Domain Ω Γ)
    (hν : 0 < ν) (hd : 0 < δ) (hB : Poisson B)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hq : ‖q‖^2 + ν⁻¹ * cost F 0 b ≤ R) (ht : t ∈ Icc 0 b) : ‖z t‖^2 ≤ R := by
  induction h with
  | first p => exact (p.control dom hν hf ht).trans hq
  | @next b z G V prior p ih =>
    have hb := hd.le.trans (prior.length hd)
    obtain ⟨hprior,hp⟩ := prior.local_budget dom hν hd hB hf hq
    rcases le_or_gt t b with htb|hbt
    · rw [stitch_left _ _ htb]
      exact ih (hf.mono_measure (Measure.restrict_mono_set _
        (Icc_subset_Icc_right (le_add_of_nonneg_right hd.le)))) hprior ⟨ht.1,htb⟩
    · rw [stitch_right _ _ hbt]
      have ht' : t-b ∈ Icc 0 δ := ⟨sub_nonneg.mpr hbt.le,by linarith [ht.2]⟩
      exact (p.control dom hν (shift_mem hb hd.le hf) ht').trans hp

/-- Both estimates in the reset argument, with one constant before the
choice of mesh size, incoming vorticity, and body force. -/
theorem mesh_estimates (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ M > 0, ∀ {δ : ℝ} {q e : Scalar Ω} {B : Scalar Ω →L[ℝ] H Ω} {F : ℝ → H Ω}
        {z : ℝ → Scalar Ω} {G V : ℝ → H Ω}, Mesh ν δ F q e B b z G V → 0 < δ → Poisson B →
      MemLp F 2 (volume.restrict (Icc 0 b)) → ‖q‖^2 + ν⁻¹ * cost F 0 b ≤ R →
      (∀ t ∈ Icc 0 b, ‖z t‖^2 + ν * cost G 0 b ≤ M) ∧
      ∃ D, PiecewiseDerivative B b z D ∧ cost D 0 b ≤ M := by
  obtain ⟨C,hC,hc⟩ := flux_control dom hν hR
  let K := C * (b + R/ν + R*ν)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨2*R + K + 1,by positivity,?_⟩
  intro δ q e B F z G V h hd hB hf hq
  have hg := h.dissipation dom hν hd hB hf hq
  constructor
  · intro t ht
    have hi := h.enstrophy dom hν hd hB hf hq ht
    have hg' := (le_div_iff₀ hν).mp hg
    linarith only [hi,hg',hk]
  · obtain ⟨D,hD,hD'⟩ := h.negative_derivative dom hν hd hB hf hq hc
    have hF : cost F 0 b ≤ R*ν := by
      rw [mul_comm R,← inv_mul_le_iff₀ hν]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans hq
    refine ⟨D,hD,hD'.trans ?_⟩
    have hu : C * (b + cost G 0 b + cost F 0 b) ≤ K :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hg _) hF) hC
    linarith only [hu,hR]

end SingleControl.Reset
