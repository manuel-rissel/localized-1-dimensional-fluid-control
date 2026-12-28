module
public import SingleControl.InjectGeometric
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Positivity of the divergence integral near an outward boundary -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


def rise (t : ℝ) := Real.smoothTransition (1+t)

theorem rise_smooth : ContDiff ℝ ∞ rise :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)

theorem rise_mono : Monotone rise :=
  fun _ _ h => Real.smoothTransition.monotone (add_le_add_right h _)

theorem rise_zero {t : ℝ} (ht : t < -1) : rise t = 0 ∧ deriv rise t = 0 := by
  have he : rise =ᶠ[𝓝 t] 0 := by
    filter_upwards [gt_mem_nhds ht] with x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  exact ⟨he.eq_of_nhds,by simp [he.deriv_eq]⟩

theorem Depth.rise_limit (hf : Depth Ω f) (dom : Domain Ω Γ) (hv : ContDiff ℝ ∞ V) :
    Tendsto (fun r : ℝ => ∫ x in Ω, sectionValue rise r f x * divergence V x)
      (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hi := (continuous_mem dom (divergence_smooth hv).continuous).integrable (by norm_num)
  conv_rhs => rw [← integral_zero (μ := volume.restrict Ω) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi.norm
  · filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (hf.interior x hx))] with r hr
    have he : f x/r < -1 := (div_lt_iff₀ hr.1).mpr (by linarith [hr.2])
    simp [sectionValue,(rise_zero he).1]
  · exact Eventually.of_forall fun r =>
      (((section_smooth rise_smooth hf.smooth r).continuous).mul
        (divergence_smooth hv).continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
    rw [norm_mul,Real.norm_eq_abs]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (Real.smoothTransition.nonneg _),
      Real.smoothTransition.le_one _⟩

theorem Depth.outward_near (hf : Depth Ω f) (dom : Domain Ω Γ)
    (hv : ContDiff ℝ ∞ V) (hn : ∀ x ∈ frontier Ω, 0 < ⟪V x,gradient f x⟫_ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ Ω, |f x| ≤ r → 0 ≤ ⟪V x,gradient f x⟫_ℝ := by
  let E := closure Ω ∩ {x | ⟪V x,gradient f x⟫_ℝ ≤ 0}
  have hk : IsCompact E := dom.bounded.isCompact_closure.inter_right
    (isClosed_le (hv.continuous.inner (continuous_gradient hf.smooth)) continuous_const)
  by_cases h : E.Nonempty
  · obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn h hf.smooth.continuous.abs.continuousOn
    have hi : x ∈ Ω := by
      by_contra hz
      exact (hn x ⟨hx.1,fun hv => hz (interior_subset hv)⟩).not_ge hx.2
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (hf.interior x hi).ne)] with r hr
    exact fun _ hy hd => le_of_not_ge fun he =>
      hr.2.not_ge ((hm ⟨subset_closure hy,he⟩).trans hd)
  · exact Eventually.of_forall fun _ y hy _ =>
      le_of_not_ge fun he => h ⟨y,subset_closure hy,he⟩

end SingleControl.Injection
