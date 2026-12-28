module
public import SingleControl.MotionUniqueLady
public import SingleControl.AppendixEstimatesIdentity

/-! The planar space-time interpolation inequality, with no tangency
or zero-boundary restriction on the velocity. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Wall.Kinetic (Fourth ScalarLady scalar_lady Interior fourth_of_integral)
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b C M : ℝ} {Ω Γ : Set Plane}
local notation "μ" => volume.restrict (Icc a b)
local notation "ν" => volume.restrict Ω
variable {E : Type} [NormedAddCommGroup E]

def fourth (z : Lp E 2 ν) := (eLpNorm (⇑z) 4 ν).toReal

theorem fourth_measurable {u : ℝ → Lp E 2 ν} (h : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t => fourth (u t)) μ := by
  let : MeasurableSpace (Lp E 2 ν) := borel _
  let : BorelSpace (Lp E 2 ν) := ⟨rfl⟩
  have hl : LowerSemicontinuous (fun z : Lp E 2 ν => eLpNorm ⇑z 4 ν) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    apply IsSeqClosed.isClosed
    intro x p hx hp
    exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hx)
      (tendstoInMeasure_of_tendsto_Lp hp) (fun _ => Lp.aestronglyMeasurable _)
  exact (hl.measurable.ennreal_toReal.comp_aemeasurable h.aemeasurable).aestronglyMeasurable

structure FourthTime (a b : ℝ) (u : ℝ → Lp E 2 (volume.restrict Ω)) (B : ℝ) : Prop where
  spatial : ∀ᵐ t ∂volume.restrict (Icc a b), MemLp (⇑(u t)) 4 (volume.restrict Ω)
  temporal : IntegrableOn (fun t => fourth (u t)^4) (Icc a b)
  bound : (∫ t in Icc a b, fourth (u t)^4) ≤ B

theorem integrate_fourth {u : ℝ → Lp E 2 ν} {s : ℝ → ℝ} (hc : 0 ≤ C)
    (hu : AEStronglyMeasurable u μ) (hm : ∀ᵐ t ∂μ, ‖u t‖ ≤ M)
    (hs : MemLp s 2 μ) (h₀ : ∀ᵐ t ∂μ, 0 ≤ s t)
    (h : ∀ᵐ t ∂μ, Fourth Ω (⇑(u t)) (C * ‖u t‖ * s t)) :
    FourthTime a b u ((C*M)^2 * ∫ t in Icc a b, (s t)^2) := by
  have hi := ((memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs).const_mul ((C*M)^2)
  have hb : ∀ᵐ t ∂μ, fourth (u t)^4 ≤ (C*M)^2 * (s t)^2 := by
    filter_upwards [hm,h₀,h] with t ht ht' h₁
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) (h₁.bound.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc) ht')) _
  have hj : IntegrableOn (fun t => fourth (u t)^4) (Icc a b) := by
    refine hi.mono' ((fourth_measurable hu).pow 4) ?_
    filter_upwards [hb] with t ht
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨h.mono (fun _ ht => ht.mem),hj,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hj hi hb

theorem bounded_vector (dom : Domain Ω Γ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ u : H1 Ω, Fourth Ω (⇑(u.val 0)) (K * ‖u.val 0‖ * ‖u‖)) ∧
      ∀ {a b M : ℝ} (u : ℝ → H1 Ω), MemLp u 2 (volume.restrict (Icc a b)) →
      (∀ᵐ t ∂volume.restrict (Icc a b), ‖(u t).val 0‖ ≤ M) →
      FourthTime a b (fun t => (u t).val 0) ((K*M)^2 * ∫ t in Icc a b, ‖u t‖^2) := by
  obtain ⟨C,h⟩ := scalar_lady dom
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.nonneg
  refine ⟨4*C,hc,h.velocity,?_⟩
  intro a b M u hu hm
  have hval : Continuous (fun v : H1 Ω => v.val 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => H Ω) 0).continuous.comp continuous_subtype_val
  exact integrate_fourth hc (hval.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    hm hu.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ => h.velocity _)

theorem bounded_scalar (dom : Domain Ω Γ) :
    ∃ K : ℝ, ScalarLady Ω K ∧
      ∀ {a b M : ℝ} (u : ℝ → Scalar Ω) (G : ℝ → H Ω), MemLp u 2 (volume.restrict (Icc a b)) →
      MemLp G 2 (volume.restrict (Icc a b)) →
      (∀ᵐ t ∂volume.restrict (Icc a b), Interior (u t) (G t)) →
      (∀ᵐ t ∂volume.restrict (Icc a b), ‖u t‖ ≤ M) →
      FourthTime a b u ((K*M)^2 * ∫ t in Icc a b, (‖u t‖+‖G t‖)^2) := by
  obtain ⟨K,h⟩ := scalar_lady dom
  refine ⟨K,h,?_⟩
  intro a b M u G hu hg he hm
  exact integrate_fourth h.nonneg hu.aestronglyMeasurable hm (hu.norm.add hg.norm)
    (Eventually.of_forall fun t => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (he.mono fun _ ht => h.estimate _ _ ht)

end SingleControl.AppendixEstimates
