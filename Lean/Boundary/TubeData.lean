module

public import Boundary.TubeCalculus
import PDE.Analysis.MeasureTheory.Lp.Continuous

/-!
# The moving comparison function in spatial L²

Compactness of the range of the centre and radius gives a common
spatial bound on each continuous coefficient. The velocity of the
centre and the derivative of the radius enter only linearly.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

variable {Ω : Set Plane}

private theorem tube_field {E : Type*} [NormedAddCommGroup E]
    (hb : Bornology.IsBounded Ω) {S : ℝ} {y : ℝ → Vec × ℝ}
    (hy : ContinuousOn y (Icc 0 S)) (F : Vec × ℝ → Plane → E)
    (hf : Continuous (Function.uncurry F)) :
    ∃ u : ℝ → Lp E 2 (volume.restrict Ω), ContinuousOn u (Icc 0 S) ∧
      ∀ t, ⇑(u t) =ᵐ[volume.restrict Ω] F (y t) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hc (t : ℝ) : Continuous (F (y t)) := hf.comp (continuous_const.prodMk continuous_id)
  have hx : ∀ᵐ x ∂volume.restrict Ω, x ∈ closure Ω :=
    ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)
  have hm (t : ℝ) : MemLp (F (y t)) 2 (volume.restrict Ω) := by
    obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hc t).continuousOn
    exact MemLp.of_bound (hc t).aestronglyMeasurable C (hx.mono fun x h => hC x h)
  let u (t : ℝ) := (hm t).toLp (F (y t))
  have hu (t : ℝ) : ⇑(u t) =ᵐ[volume.restrict Ω] F (y t) := (hm t).coeFn_toLp
  refine ⟨u,?_,hu⟩
  obtain ⟨C,hC⟩ := ((isCompact_Icc.image_of_continuousOn hy).prod
    hb.isCompact_closure).exists_bound_of_continuousOn hf.continuousOn
  have hbound {s : ℝ} (hs : s ∈ Icc 0 S) {x : Plane} (h : x ∈ closure Ω) :
      ‖F (y s) x‖ ≤ C := hC (y s,x) ⟨mem_image_of_mem y hs,h⟩
  intro t ht
  have he (s : ℝ) : ‖u s - u t‖^2 = ∫ x in Ω, ‖F (y s) x - F (y t) x‖^2 := by
    rw [Lp.norm_sq_eq_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u s) (u t),hu s,hu t] with x h h₁ h₂
    rw [h,Pi.sub_apply,h₁,h₂]
  have hlim : Tendsto (fun s => ‖u s - u t‖^2) (𝓝[Icc 0 S] t) (𝓝 0) := by
    simp_rw [he]
    conv_rhs => rw [← integral_zero (μ := volume.restrict Ω) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C+C)^2)
    · exact Eventually.of_forall fun s => (((hc s).sub (hc t)).norm.pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [hx] with x h
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hbound hs h) (hbound ht h))) 2
    · exact integrable_const _
    · filter_upwards with x
      have hy' : Tendsto y (𝓝[Icc 0 S] t) (𝓝 (y t)) := hy t ht
      have hl : Tendsto (fun s => F (y s) x) (𝓝[Icc 0 S] t) (𝓝 (F (y t) x)) :=
        (hf.tendsto (y t,x)).comp (hy'.prodMk_nhds tendsto_const_nhds)
      simpa using ((hl.sub_const (F (y t) x)).norm.pow 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hlim.sqrt

theorem tube_data (hb : Bornology.IsBounded Ω) (κ η M : ℝ) {S : ℝ}
    {z v : ℝ → Vec} {r d : ℝ → ℝ}
    (hz : ContinuousOn z (Icc 0 S)) (hr : ContinuousOn r (Icc 0 S))
    (hv : MemLp v 2 (volume.restrict (Icc 0 S)))
    (hd : MemLp d 2 (volume.restrict (Icc 0 S))) :
    ∃ (Q : ℝ → Scalar Ω) (G : ℝ → H Ω) (L A : ℝ → Scalar Ω),
      ContinuousOn Q (Icc 0 S) ∧ ContinuousOn G (Icc 0 S) ∧ ContinuousOn L (Icc 0 S) ∧
      MemLp A 2 (volume.restrict (Icc 0 S)) ∧
      ∀ t ∈ Icc 0 S, ∀ᵐ x ∂volume.restrict Ω,
        Q t x = tubeCap κ η M (z t) (r t) x ∧
        G t x = gradient (tubeCap κ η M (z t) (r t)) x ∧
        L t x = tubeLap κ M (z t) (r t) x ∧
        A t x = tubeSpeed κ M (z t) (v t) (r t) (d t) x := by
  have hy := hz.prodMk hr
  obtain ⟨Q,hQ,eQ⟩ := tube_field hb hy (fun p => tubeCap κ η M p.1 p.2) (by
    change Continuous (fun p : (Vec × ℝ) × Plane => tubeCap κ η M p.1.1 p.1.2 p.2)
    simp only [tubeCap,tubeExp,← vectorEquiv_apply,div_eq_mul_inv]
    fun_prop)
  obtain ⟨G,hG,eG⟩ := tube_field hb hy (fun p => gradient (tubeCap κ η M p.1 p.2)) (by
    change Continuous (fun p : (Vec × ℝ) × Plane => gradient (tubeCap κ η M p.1.1 p.1.2) p.2)
    simp only [tubeCap_gradient,tubeExp,← vectorEquiv_apply,div_eq_mul_inv]
    fun_prop)
  obtain ⟨L,hL,eL⟩ := tube_field hb hy (fun p => tubeLap κ M p.1 p.2) (by
    change Continuous (fun p : (Vec × ℝ) × Plane => tubeLap κ M p.1.1 p.1.2 p.2)
    simp only [tubeLap,tubeExp,← vectorEquiv_apply,div_eq_mul_inv]
    fun_prop)
  obtain ⟨B,hB,eB⟩ := tube_field hb hy
    (fun p x => M * tubeExp κ p.1 p.2 x * (2 * p.2 / κ)) (by
      simp only [tubeExp,← vectorEquiv_apply,div_eq_mul_inv]
      fun_prop)
  let U (i : Fin 2) (t : ℝ) := component Ω i (G t)
  let C (i : Fin 2) (t : ℝ) := v t i • U i t
  let A (t : ℝ) := -(C 0 t + C 1 t + d t • B t)
  have htop {u : ℝ → Scalar Ω} (hu : ContinuousOn u (Icc 0 S)) :
      MemLp u ∞ (volume.restrict (Icc 0 S)) :=
    ContinuousOn.memLp_of_subset_isCompact hu isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hC (i : Fin 2) : MemLp (C i) 2 (volume.restrict (Icc 0 S)) :=
    (hv.eval_piLp i).smul (htop ((component Ω i).continuous.comp_continuousOn hG))
  have hA : MemLp A 2 (volume.restrict (Icc 0 S)) :=
    (((hC 0).add (hC 1)).add (hd.smul (htop hB))).neg
  refine ⟨Q,G,L,A,hQ,hG,hL,hA,?_⟩
  intro t _
  have hc (i : Fin 2) : ∀ᵐ x ∂volume.restrict Ω, C i t x = v t i * G t x i := by
    filter_upwards [Lp.coeFn_smul (v t i) (U i t),component_ae Ω i (G t)] with x hs he
    unfold C
    rw [hs,Pi.smul_apply,smul_eq_mul,show U i t x = G t x i from he]
  filter_upwards [eQ t,eG t,eL t,eB t,hc 0,hc 1,Lp.coeFn_smul (d t) (B t),
    Lp.coeFn_add (C 0 t) (C 1 t),Lp.coeFn_add (C 0 t + C 1 t) (d t • B t),
    Lp.coeFn_neg (C 0 t + C 1 t + d t • B t)] with x hq hg hl hb h₀ h₁ hd ha hsum hn
  refine ⟨hq,hg,hl,?_⟩
  unfold A
  rw [hn,Pi.neg_apply,hsum,Pi.add_apply,ha,Pi.add_apply,h₀,h₁,hd,Pi.smul_apply,hb,hg]
  simp only [smul_eq_mul,tubeCap_gradient,PiLp.smul_apply,tubeSpeed,PiLp.inner_apply,
    Fin.sum_univ_two,Real.inner_apply,div_eq_mul_inv]
  ring

end LocalizedBoundary
