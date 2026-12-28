module
public import SingleControl.InjectMixed
public import Boundary.ScalarProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport of a scalar with nonzero boundary trace -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}


/- The product estimates of Boundary.ScalarProduct only use the scalar
trace to infer spatial L⁴. Here we start with L⁴ itself. -/
private theorem vel_four (l : VelocityInterpolation Ω K) (u : X Ω) :
    MemLp ⇑(val Ω u) 4 (volume.restrict Ω) := by
  apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable _) (by norm_num)
    (by norm_num)).mp
  simpa [IntegrableOn] using l.integrable u

private theorem four_pair : ENNReal.HolderTriple 4 4 2 := by
  constructor
  rw [← ENNReal.ofReal_toReal (show (4:ℝ≥0∞)⁻¹ + 4⁻¹ ≠ ∞ by finiteness),
    ← ENNReal.ofReal_toReal (show (2:ℝ≥0∞)⁻¹ ≠ ∞ by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem product_ae (l : VelocityInterpolation Ω K) (u : X Ω)
    {z : Scalar Ω} (hg : MemLp ⇑z 4 (volume.restrict Ω)) :
    ⇑(advect u z) =ᵐ[volume.restrict Ω] fun x => z x • val Ω u x := by
  let := four_pair
  have hm : MemLp (⇑z • ⇑(val Ω u)) 2 (volume.restrict Ω) := hg.smul (vel_four l u)
  rw [advect, dite_eq_left hm]
  exact hm.coeFn_toLp

theorem product_sq (l : VelocityInterpolation Ω K) (u : X Ω)
    {z : Scalar Ω} (hg : MemLp ⇑z 4 (volume.restrict Ω)) :
    ‖advect u z‖ ^ 2 ≤ K * ‖val Ω u‖ * ‖curl Ω u‖ * (scalarFour z)^2 := by
  let := four_pair
  have hk := l.nonneg
  have hu := vel_four l u
  have he := l.estimate u
  rw [FlowAnalysis.CompactLadyzhenskaya.integral_norm_pow_eq _
    (Lp.aestronglyMeasurable (val Ω u)) 4 (by norm_num)] at he
  have hs : (eLpNorm ⇑(val Ω u) 4 (volume.restrict Ω)).toReal ^ 2 ≤
      K * ‖val Ω u‖ * ‖curl Ω u‖ := by
    apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
    rw [← pow_mul]
    simpa using he
  have hp : ‖advect u z‖ ≤ scalarFour z *
      (eLpNorm ⇑(val Ω u) 4 (volume.restrict Ω)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (product_ae l u hg), scalarFour, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top hu.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hu.aestronglyMeasurable)
  refine (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans ?_
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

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
theorem product_aestronglyMeasurable {μ : Measure ℝ} {u : ℝ → X Ω}
    {z : ℝ → Scalar Ω} (l : VelocityInterpolation Ω K)
    (hu : AEStronglyMeasurable u μ) (hz : AEStronglyMeasurable z μ)
    (hg : ∀ᵐ t ∂μ, MemLp ⇑(z t) 4 (volume.restrict Ω)) :
    AEStronglyMeasurable (fun t => advect (u t) (z t)) μ := by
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
  have hV := (val Ω).continuous.comp_aestronglyMeasurable hu
  refine (hP.comp_aemeasurable (hz.prodMk hV).aemeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [hg] with t ht
  exact congrFun hPe (⟨((z t,val Ω (u t)),advect (u t) (z t)),product_ae l (u t) ht⟩ :
    productGraph Ω)

end SingleControl.Injection
