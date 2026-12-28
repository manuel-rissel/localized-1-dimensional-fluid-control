module
public import SingleControl.ConeWeight
public import Mathlib.Tactic.FieldSimp

/-! # Exact scalar description of the closed pulse cone -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


/-- Sign constraint with an explicit condition at the possible atom at 0. -/
def signed (μ : Measure ℝ) : ClosedCone (Space μ) where
  carrier := {H | ∀ᵐ r ∂μ, r * H r ≤ 0 ∧ (r = 0 → H r = 0)}
  zero := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with r hr
    change (0 : Space μ) r = 0 at hr
    simp only [hr,mul_zero,le_refl,implies_true,and_self]
  add := by
    intro H K hH hK
    filter_upwards [hH,hK,Lp.coeFn_add H K] with r h k he
    simp only [he,Pi.add_apply,mul_add]
    exact ⟨add_nonpos h.1 k.1,fun h0 => by rw [h.2 h0,k.2 h0,add_zero]⟩
  scale := by
    intro c H hc hH
    filter_upwards [hH,Lp.coeFn_smul c H] with r h he
    simp only [he,Pi.smul_apply,smul_eq_mul,mul_left_comm r c]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hc h.1,fun h0 => by rw [h.2 h0,mul_zero]⟩
  closed := by
    apply IsSeqClosed.isClosed
    intro u H hu hd
    obtain ⟨ns,_,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hd).exists_seq_tendsto_ae
    have hh : ∀ᵐ r ∂μ, ∀ i, r * u i r ≤ 0 ∧ (r = 0 → u i r = 0) :=
      ae_all_iff.mpr hu
    filter_upwards [ht,hh] with r hr h
    refine ⟨le_of_tendsto (tendsto_const_nhds.mul hr)
      (Eventually.of_forall fun i => (h (ns i)).1),?_⟩
    intro hz
    exact tendsto_nhds_unique hr (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ((h (ns i)).2 hz).symm))

variable {μ : Measure ℝ} {C : ClosedCone (Space μ)} {Φ : ℝ → I} {R : ℝ}

/-- Density of continuous representatives, in the form needed for the
weighted reduction. -/
theorem dense_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Dense {u : Space μ | ∃ g : ℝ → ℝ, Continuous g ∧ ⇑u =ᵐ[μ] g} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g,_,hg,hc,hm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  refine ⟨hm.toLp g,⟨g,hc,hm.coeFn_toLp⟩,?_⟩
  rw [dist_eq_norm,← Lp.toLp_coeFn f (Lp.memLp f),← MemLp.toLp_sub,Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; exact half_lt_self hε)


/-- Closedness and the positive-part projection extend the continuous
directions to all L² multipliers of the coordinate. -/
theorem positive_multipliers (hw : MemLp (fun r : ℝ => -r) 2 μ)
    (ha : ∀ g : ℝ → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      Contains C (fun r => -r * g r))
    (u : Space (weighted μ id (fun r => -r))) :
    pull μ measurable_id.neg measurable_id (Lp.posPart u) ∈ C.carrier := by
  let ν := weighted μ id (fun r => -r)
  have : IsFiniteMeasure ν := finite_weighted id hw
  let T : Space ν →ₗᵢ[ℝ] Space μ := pull μ measurable_id.neg measurable_id
  have hc : IsClosed {f : Space ν | T (Lp.posPart f) ∈ C.carrier} :=
    C.closed.preimage (T.continuous.comp Lp.continuous_posPart)
  apply hc.closure_subset
  refine closure_mono ?_ (dense_continuous ν u)
  rintro f ⟨g,hg,he⟩
  have hh : ⇑(Lp.posPart f) =ᵐ[ν] fun r => max (g r) 0 := by
    filter_upwards [he,Lp.coeFn_posPart f] with r h h'
    rw [h',h]
  have he' : ⇑(T (Lp.posPart f)) =ᵐ[μ] fun r => -r * max (g r) 0 :=
    pull_congr measurable_id.neg measurable_id hh
  exact ((ha _ (hg.max continuous_const) (fun _ => le_max_right _ _)).congr he'.symm).mem

/-- The r²-weight absorbs division by r near zero. The vanishing
condition at zero is used exactly when reconstructing the input. -/
theorem signed_subset_of_continuous (hw : MemLp (fun r : ℝ => -r) 2 μ)
    (ha : ∀ g : ℝ → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      Contains C (fun r => -r * g r)) : (signed μ).carrier ⊆ C.carrier := by
  intro H hH
  let g : ℝ → ℝ := fun r => max (-H r / r) 0
  have hg : Measurable g :=
    ((Lp.stronglyMeasurable H).measurable.neg.div measurable_id).max measurable_const
  have he : (fun r => -r * g r) =ᵐ[μ] ⇑H := by
    change ∀ᵐ r ∂μ, r * H r ≤ 0 ∧ (r = 0 → H r = 0) at hH
    filter_upwards [hH] with r h
    rcases lt_trichotomy r 0 with h'|h'|h'
    · have hnon : 0 ≤ -H r / r :=
        div_nonneg_of_nonpos (by nlinarith [h.1]) h'.le
      simp only [g,max_eq_left hnon,neg_mul,mul_div_cancel₀ _ h'.ne,neg_neg]
    · rw [h.2 h',h',neg_zero,zero_mul]
    · have hnon : 0 ≤ -H r / r := div_nonneg (by nlinarith [h.1]) h'.le
      simp only [g,max_eq_left hnon,neg_mul,mul_div_cancel₀ _ h'.ne',neg_neg]
  let ν := weighted μ id (fun r => -r)
  have hm : MemLp g 2 ν := (memLp_weighted measurable_id.neg measurable_id hg).mp
    (MemLp.ae_eq he.symm (Lp.memLp H))
  let u := hm.toLp g
  have hp : Lp.posPart u = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart u, hm.coeFn_toLp] with r h₁ h₂
    change u r = g r at h₂
    rw [h₁,h₂,max_eq_left (show 0 ≤ g r from le_max_right _ _)]
  have hT : pull μ measurable_id.neg measurable_id u = H :=
    Lp.ext ((pull_congr measurable_id.neg measurable_id hm.coeFn_toLp).trans he)
  simpa only [hp,hT] using positive_multipliers hw ha u

/-- The lower inclusion of Corollary A.9 in scalar coordinates. -/
theorem Monomials.signed_subset [IsFiniteMeasure μ] (h : Monomials C Φ)
    (hΦ : Continuous Φ) (hi : StrictMono Φ)
    (hR : 0 ≤ R) (hb : ∀ᵐ r ∂μ, |r| ≤ R) :
    (signed μ).carrier ⊆ C.carrier := by
  refine signed_subset_of_continuous
    (MemLp.of_bound measurable_id.neg.aestronglyMeasurable R ?_)
    (h.continuous hΦ hi hR hb)
  simpa [Real.norm_eq_abs] using hb


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Transport of a closed cone along an isometry from a complete space. -/
def ClosedCone.image (C : ClosedCone (Space μ)) (T : Space μ →ₗᵢ[ℝ] Y) :
    ClosedCone Y where
  carrier := T '' C.carrier
  zero := ⟨0,C.zero,map_zero T⟩
  add := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+v,C.add hu hv,map_add T _ _⟩
  scale := by
    rintro c _ hc ⟨u,hu,rfl⟩
    exact ⟨c • u,C.scale hc hu,map_smul T _ _⟩
  closed := T.isometry.isClosedEmbedding.isClosedMap C.carrier C.closed

/-- Corollary A.9 at the level of an arbitrary isometric representation.
The two analytic inputs are separated into sign and generation. -/
theorem identify [IsFiniteMeasure μ] (T : Space μ →ₗᵢ[ℝ] Y)
    {S : Set Y} (hs : S ⊆ T '' (signed μ).carrier)
    (h : Monomials ((ClosedCone.generated S).preimage T.toContinuousLinearMap) Φ)
    (hΦ : Continuous Φ) (hi : StrictMono Φ)
    (hR : 0 ≤ R) (hb : ∀ᵐ r ∂μ, |r| ≤ R) :
    (ClosedCone.generated S).carrier = T '' (signed μ).carrier := by
  apply Subset.antisymm
  · exact fun _ hy => hy ((signed μ).image T) hs
  · rintro _ ⟨u,hu,rfl⟩
    exact h.signed_subset hΦ hi hR hb hu

end SingleControl.Cone
