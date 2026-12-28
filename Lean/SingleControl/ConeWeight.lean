module
public import SingleControl.ConeBernstein
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Weighted pullback of a scalar pulse -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q w : α → ℝ}

/-- Distribution of q under the measure |w|² dμ. -/
def weighted (μ : Measure α) (q w : α → ℝ) : Measure ℝ :=
  (μ.withDensity (fun x => ‖w x‖ₑ ^ 2)).map q

theorem finite_weighted (q : α → ℝ) (hw : MemLp w 2 μ) :
    IsFiniteMeasure (weighted μ q w) := by
  have hi : MemLp w (↑(2:ℕ)) μ := by simpa using hw
  have : IsFiniteMeasure (μ.withDensity (fun x => ‖w x‖ₑ ^ 2)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa [HasFiniteIntegral] using (hi.integrable_enorm_pow (by decide)).hasFiniteIntegral
  exact Measure.isFiniteMeasure_map _ _

theorem eLp_weighted (hw : Measurable w) (hq : Measurable q)
    {f : ℝ → ℝ} (hf : Measurable f) :
    eLpNorm (fun x => w x * f (q x)) 2 μ = eLpNorm f 2 (weighted μ q w) := by
  change eLpNorm (w * (f ∘ q)) 2 μ = _
  rw [weighted,eLpNorm_map_measure hf.aestronglyMeasurable hq.aemeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
      (hw.mul (hf.comp hq)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
      (hf.comp hq).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [lintegral_withDensity_eq_lintegral_mul μ (hw.enorm.pow_const 2)
    ((hf.comp hq).enorm.pow_const 2)]
  simp only [Pi.mul_apply,enorm_mul,mul_pow,Function.comp_apply]

theorem memLp_weighted (hw : Measurable w) (hq : Measurable q)
    {f : ℝ → ℝ} (hf : Measurable f) :
    MemLp (fun x => w x * f (q x)) 2 μ ↔ MemLp f 2 (weighted μ q w) := by
  rw [memLp_iff,memLp_iff,eLp_weighted hw hq hf]

theorem weighted_congr (hw : Measurable w) (hq : Measurable q)
    {f g : ℝ → ℝ} (h : f =ᵐ[weighted μ q w] g) :
    (fun x => w x * f (q x)) =ᵐ[μ] fun x => w x * g (q x) := by
  have h' := (ae_withDensity_iff (hw.enorm.pow_const 2)).mp
    (ae_of_ae_map hq.aemeasurable h)
  filter_upwards [h'] with x hx
  by_cases hz : w x = 0
  · simp [hz]
  · simp only [hx (pow_ne_zero 2 (enorm_ne_zero.mpr hz))]


def liftFn (hw : Measurable w) (hq : Measurable q) (f : Space (weighted μ q w)) :
    Lp ℝ 2 μ :=
  ((memLp_weighted hw hq (Lp.stronglyMeasurable f).measurable).mpr (Lp.memLp f)).toLp _

theorem liftFn_ae (hw : Measurable w) (hq : Measurable q)
    (f : Space (weighted μ q w)) :
    ⇑(liftFn hw hq f) =ᵐ[μ] fun x => w x * f (q x) :=
  MemLp.coeFn_toLp _

/-- The linear isometry H ↦ w · H(q) on the weighted L² space. -/
def pull (μ : Measure α) (hw : Measurable w) (hq : Measurable q) :
    Space (weighted μ q w) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := liftFn hw hq
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [liftFn_ae hw hq (f+g), Lp.coeFn_add (liftFn hw hq f) (liftFn hw hq g),
      liftFn_ae hw hq f, liftFn_ae hw hq g, weighted_congr hw hq (Lp.coeFn_add f g)]
      with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,Pi.add_apply,h₃,h₄]
    simpa only [Pi.add_apply,mul_add] using h₅
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [liftFn_ae hw hq (c • f), Lp.coeFn_smul c (liftFn hw hq f),
      liftFn_ae hw hq f, weighted_congr hw hq (Lp.coeFn_smul c f)] with x h₁ h₂ h₃ h₄
    change liftFn hw hq (c • f) x = (c • liftFn hw hq f) x
    simp only [h₁,h₂,Pi.smul_apply,smul_eq_mul,h₃]
    exact h₄.trans (mul_left_comm _ _ _)
  norm_map' := by
    intro f
    change ‖liftFn hw hq f‖ = ‖f‖
    rw [liftFn,Lp.norm_toLp,eLp_weighted hw hq (Lp.stronglyMeasurable f).measurable,
      Lp.norm_def]

theorem pull_ae (hw : Measurable w) (hq : Measurable q)
    (f : Space (weighted μ q w)) :
    ⇑(pull μ hw hq f) =ᵐ[μ] fun x => w x * f (q x) :=
  liftFn_ae hw hq f

theorem pull_congr (hw : Measurable w) (hq : Measurable q)
    {f : Space (weighted μ q w)} {g : ℝ → ℝ} (he : ⇑f =ᵐ[weighted μ q w] g) :
    ⇑(pull μ hw hq f) =ᵐ[μ] fun x => w x * g (q x) :=
  (pull_ae hw hq f).trans (weighted_congr hw hq he)

end SingleControl.Cone
