module

public import Boundary.Dirichlet
public import Boundary.Statement
public import PDE.Spaces.Sobolev.Calculus.Slicing.ACLClosure

/-! # Limits of zero-extended tests along almost every line -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open scoped ENNReal
open SobolevSpace.Slices

/-- Zero extensions of the smooth representatives converge in space L¹.
The coordinate change is either the identity or interchange of the two axes. -/
theorem extend_l1 (dom : Domain Ω Γ) {u : Scalar Ω} {s : ℕ → Scalar Ω}
    {f : ℕ → Plane → ℝ} (hs : Tendsto s atTop (𝓝 u))
    (hf : ∀ n, f n =ᵐ[volume.restrict Ω] s n)
    (ho : ∀ n, tsupport (f n) ⊆ Ω) {e : Plane → Plane}
    (he : MeasurePreserving e volume volume) :
    Integrable (Ω.indicator (⇑u) ∘ e) ∧
    (∀ n, Integrable (f n ∘ e)) ∧
    Tendsto (fun n => eLpNorm (f n ∘ e - Ω.indicator (⇑u) ∘ e) 1 volume) atTop (𝓝 0) := by
  have hm := dom.isOpen.measurableSet
  let μ := (volume : Measure Plane).restrict Ω
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict Ω from rfl,Measure.restrict_apply_univ]
    exact dom.bounded.measure_lt_top⟩
  have hi : Integrable (Ω.indicator (⇑u)) := (integrable_indicator_iff hm).mpr
    ((Lp.memLp u).integrable (by norm_num))
  have hie (n : ℕ) : Ω.indicator (f n) = f n := indicator_eq_self.2
    ((subset_tsupport _).trans (ho n))
  have hif (n : ℕ) : Integrable (f n) := by
    rw [← hie n]
    exact (integrable_indicator_iff hm).mpr
      (((Lp.memLp (s n)).integrable (by norm_num)).congr (hf n).symm)
  refine ⟨(he.integrable_comp hi.aestronglyMeasurable).mpr hi,
    fun n => (he.integrable_comp (hif n).aestronglyMeasurable).mpr (hif n),?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hs
  let C := (μ univ) ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have ht := ENNReal.Tendsto.mul_const hs (Or.inr hC)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => ?_)
  change eLpNorm ((f n - Ω.indicator (⇑u)) ∘ e) 1 volume ≤ _
  rw [eLpNorm_comp_measurePreserving ((hif n).sub hi).aestronglyMeasurable he,
    ← hie n,show Ω.indicator (f n) - Ω.indicator (⇑u) =
      Ω.indicator (f n - ⇑u) from by
        ext x; by_cases h : x ∈ Ω <;> simp [h],eLpNorm_indicator_eq_eLpNorm_restrict hm,
    eLpNorm_congr_ae ((hf n).sub (ae_eq_refl (⇑u)))]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
    ((Lp.memLp (s n)).sub (Lp.memLp u)).aestronglyMeasurable

def LineContinuous (u : Plane → ℝ) : Prop :=
  ∀ᵐ x : ℝ, ∃ v : ℝ → ℝ, Continuous v ∧ v =ᵐ[volume] (fun t => u (x,t))

theorem line_limit {u g : Plane → ℝ} {f d : ℕ → Plane → ℝ}
    (hu : Integrable u) (hg : Integrable g)
    (hf : ∀ n, Integrable (f n)) (hd : ∀ n, Integrable (d n))
    (h₁ : Tendsto (fun n => eLpNorm (f n - u) 1 volume) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => eLpNorm (d n - g) 1 volume) atTop (𝓝 0))
    (hc : ∀ n, Continuous (d n))
    (hder : ∀ n x t, HasDerivAt (fun r => f n (x,r)) (d n (x,t)) t) :
    LineContinuous u := by
  have hr (n : ℕ) (x : ℝ) : lineRepresentative (fun t => f n (x,t))
      (fun t => d n (x,t)) = (fun t => f n (x,t)) := by
    have h : Continuous (fun t => f n (x,t)) :=
      continuous_iff_continuousAt.mpr fun t => (hder n x t).continuousAt
    exact lineRepresentative_eq (h.intervalIntegrable 0 1)
      (fun a b => intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hder n x t) (((hc n).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable a b))
  have h := ae_lineRepresentative_eq_of_prod_L1_approximation (μ := volume)
    (u := u) (g := g) (u_m := f) (g_m := d) hu hg hf hd h₁ h₂ hr
  filter_upwards [h] with x hx
  refine ⟨_,?_,hx.2.2⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (absolutelyContinuousOnInterval_lineRepresentative hx.2.1
    (t-1) (t+1)).continuousOn.continuousAt
      (Icc_mem_nhds (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        (lt_of_lt_of_le (by linarith) (le_max_right _ _)))

end Planar.InletProof
