module

public import SingleControl.PulseMoved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurable spatial products in the pulse equation

The closed graph argument of Boundary.ScalarProduct applies here to
general L² factors whose product belongs to L². This covers the
nonzero trace of a packet during the slot.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Flux
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped ENNReal

variable {Ω : Set Plane} {B : ℝ} {z : Scalar Ω} {u : H Ω}

def Product (z : Scalar Ω) (u : H Ω) := MemLp (⇑z • ⇑u) 2 (volume.restrict Ω)

def term (z : Scalar Ω) (u : H Ω) : H Ω := by
  classical
  exact if h : MemLp (⇑z • ⇑u) 2 (volume.restrict Ω) then h.toLp _ else 0

theorem Product.ae (h : Product z u) :
    ⇑(term z u) =ᵐ[volume.restrict Ω] fun x => z x • u x := by
  unfold Product at h
  rw [term,dite_eq_left h]
  exact h.coeFn_toLp

theorem bounded (z : Scalar Ω) (hb : 0 ≤ B)
    (hu : ∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ B) :
    Product z u ∧ ‖term z u‖ ≤ B*‖z‖ := by
  have hm : Product z u := by
    refine ((Lp.memLp z).norm.const_mul B).mono'
      ((Lp.aestronglyMeasurable z).smul (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [hu] with x hx
    change ‖z x • u x‖ ≤ B*‖z x‖
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ⟨hm,?_⟩
  have he : ‖B • z‖ = B*‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
  rw [← he]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hm.ae,Lp.coeFn_smul B z,hu] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,norm_smul,norm_smul,Real.norm_eq_abs B,abs_of_nonneg hb,mul_comm]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

lemma fourth_product (hz : IntegrableOn (fun x => |z x|^4) Ω)
    (hu : IntegrableOn (fun x => ‖u x‖^4) Ω) :
    Product z u ∧ ‖term z u‖^2 ≤
      √(∫ x in Ω, |z x|^4)*√(∫ x in Ω, ‖u x‖^4) := by
  have hz' : MemLp (fun x => |z x|^2) 2 (volume.restrict Ω) := by
    refine (memLp_two_iff_integrable_sq (by simpa only [Real.norm_eq_abs] using!
      ((Lp.aestronglyMeasurable z).norm.pow 2))).mpr ?_
    simpa only [← pow_mul] using! hz
  have hu' : MemLp (fun x => ‖u x‖^2) 2 (volume.restrict Ω) := by
    refine (memLp_two_iff_integrable_sq ((Lp.aestronglyMeasurable u).norm.pow 2)).mpr ?_
    simpa only [Pi.pow_apply,← pow_mul] using! hu
  have hm : Product z u := by
    unfold Product
    rw [memLp_two_iff_integrable_sq_norm
      ((Lp.aestronglyMeasurable z).smul (Lp.aestronglyMeasurable u))]
    change Integrable (fun x => ‖z x • u x‖^2) (volume.restrict Ω)
    simpa only [norm_smul,mul_pow,Real.norm_eq_abs] using! hz'.integrable_mul hu'
  refine ⟨hm,?_⟩
  have he := cauchy_abs hz' hu'
  rw [Lp.norm_sq_eq_integral_norm_sq]
  refine le_trans (b := ∫ x in Ω, |z x|^2*‖u x‖^2) (le_of_eq (integral_congr_ae ?_)) ?_
  · filter_upwards [hm.ae] with x hx
    rw [hx,norm_smul,mul_pow,Real.norm_eq_abs]
  · simpa only [← pow_mul,abs_pow,abs_abs,abs_norm] using! he

private def productGraph (Ω : Set Plane) : Set ((Scalar Ω × H Ω) × H Ω) :=
  {p | ⇑p.2 =ᵐ[volume.restrict Ω] fun x => p.1.1 x • p.1.2 x}

private theorem productGraph_closed : IsClosed (productGraph Ω) := by
  apply IsSeqClosed.isClosed
  intro a p ha hp
  obtain ⟨i,hi,hi'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hp.fst_nhds.fst_nhds).exists_seq_tendsto_ae
  obtain ⟨j,hj,hj'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hp.fst_nhds.snd_nhds.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hp.snd_nhds.comp (hi.tendsto_atTop.comp hj.tendsto_atTop))).exists_seq_tendsto_ae
  have h : ∀ᵐ x ∂volume.restrict Ω, ∀ n, (a n).2 x = (a n).1.1 x • (a n).1.2 x :=
    ae_all_iff.mpr ha
  unfold productGraph
  filter_upwards [hi',hj',hk',h] with x h₁ h₂ h₃ he
  have h₄ := (h₁.comp (hj.tendsto_atTop.comp hk.tendsto_atTop)).smul
    (h₂.comp hk.tendsto_atTop)
  exact tendsto_nhds_unique h₃ (h₄.congr' (Eventually.of_forall fun n => (he (i (j (k n)))).symm))

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1000000 in
/-- The product has a closed graph. Its first projection is injective,
so the Lusin–Souslin theorem gives a Borel inverse on its range. -/
theorem measurable {μ : Measure ℝ} {v : ℝ → H Ω} {q : ℝ → Scalar Ω}
    (hv : AEStronglyMeasurable v μ) (hq : AEStronglyMeasurable q μ)
    (h : ∀ᵐ t ∂μ, Product (q t) (v t)) :
    AEStronglyMeasurable (fun t => term (q t) (v t)) μ := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasurableSpace (Scalar Ω) := borel _
  let : BorelSpace (Scalar Ω) := ⟨rfl⟩
  let : MeasurableSpace (H Ω) := borel _
  let : BorelSpace (H Ω) := ⟨rfl⟩
  have hinj : InjOn Prod.fst (productGraph Ω) := by
    rintro ⟨p,f⟩ hf ⟨q,g⟩ hq hpq
    change p = q at hpq
    subst q
    exact Prod.ext rfl (Lp.ext (EventuallyEq.trans hf (EventuallyEq.symm hq)))
  let : SecondCountableTopology (H Ω) := inferInstance
  let : SecondCountableTopology (Scalar Ω) := inferInstance
  let : PolishSpace (H Ω) := inferInstance
  let : PolishSpace (Scalar Ω) := inferInstance
  let : BorelSpace (Scalar Ω × H Ω) := inferInstance
  let : BorelSpace ((Scalar Ω × H Ω) × H Ω) := inferInstance
  have he := ContinuousOn.measurableEmbedding (productGraph_closed (Ω := Ω)).measurableSet
    continuous_fst.continuousOn hinj
  obtain ⟨P,hP,hPe⟩ := he.exists_measurable_extend
    (measurable_snd.comp measurable_subtype_coe) (fun _ => ⟨0⟩)
  refine (hP.comp_aemeasurable (hq.prodMk hv).aemeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [h] with t ht
  exact congrFun hPe (⟨((q t,v t),term (q t) (v t)),ht.ae⟩ : productGraph Ω)

end SingleControl.Pulse.Cartesian.Flux
