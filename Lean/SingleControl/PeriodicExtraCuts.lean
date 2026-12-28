module
public import Planar.TorusRotation.Unwrap
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # Flux across parallel cuts in the periodic chart

The two components of the normalized physical mean are measured on any
vertical and horizontal cut, respectively. In particular, localizing a
smooth solenoidal field in one flat chart makes every such flux vanish.
-/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalMean (physicalMean physicalMean_fst physicalMean_snd)
open PhysicalPhaseSpace (solenoidalFields)
open Planar.TorusCriterion

variable {U : SmoothField}

def vertical (U : SmoothField) (x : ℝ) := ∫ y in (0:ℝ)..1, (U.val (x,y)).1
def horizontal (U : SmoothField) (y : ℝ) := ∫ x in (0:ℝ)..1, (U.val (x,y)).2

theorem rectangle (h : U ∈ solenoidalFields) (a b c d : ℝ) :
    0 = (((∫ x in a..b, (U.val (x,d)).2) - ∫ x in a..b, (U.val (x,c)).2) +
      ∫ y in c..d, (U.val (b,y)).1) - ∫ y in c..d, (U.val (a,y)).1 := by
  have hz : ∀ p, PhysicalStress.divergence U.val p = 0 := h
  have he := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt
    (fun p => (U.val p).1) (fun p => (U.val p).2)
    (fderiv ℝ (fun p => (U.val p).1)) (fderiv ℝ (fun p => (U.val p).2))
    a c b d (smooth U).continuous.fst.continuousOn (smooth U).continuous.snd.continuousOn
    (fun p _ => ((smooth U).fst.differentiable (by simp) p).hasFDerivAt)
    (fun p _ => ((smooth U).snd.differentiable (by simp) p).hasFDerivAt)
    (by
      change IntegrableOn (PhysicalStress.divergence U.val) _ _
      rw [funext hz]; exact integrable_zero _ _ _)
  change (∫ x in a..b, ∫ y in c..d, PhysicalStress.divergence U.val (x,y)) = _ at he
  simpa only [hz, intervalIntegral.integral_zero] using he

theorem parallel_vertical (h : U ∈ solenoidalFields) (a b : ℝ) :
    vertical U a = vertical U b := by
  have he := rectangle h b a 0 1
  have hp (t : ℝ) : U.val (t,1) = U.val (t,0) := by
    simpa [Periodization.shift] using periodic U (t,0) (0,1)
  simp only [hp, sub_self, zero_add] at he
  exact sub_eq_zero.mp he.symm

theorem parallel_horizontal (h : U ∈ solenoidalFields) (a b : ℝ) :
    horizontal U a = horizontal U b := by
  have he := rectangle h 0 1 b a
  have hp (t : ℝ) : U.val (1,t) = U.val (0,t) := by
    simpa [Periodization.shift] using periodic U (0,t) (1,0)
  simp only [hp, add_sub_cancel_right] at he
  exact sub_eq_zero.mp he.symm

private theorem cell_eq : Periodization.cell 1 = Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  ext ⟨x,y⟩
  change ((0 ≤ x ∧ 0 ≤ y) ∧ (x ≤ 1 ∧ y ≤ 1)) ↔
    ((0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1))
  tauto

theorem mean_vertical (h : U ∈ solenoidalFields) (a : ℝ) :
    (physicalMean U.val).1 = vertical U a := by
  have hf := PhysicalMean.continuous_integrable U.val (smooth U).continuous
  have hi := hf.fst
  rw [physicalMean_fst _ (smooth U).continuous,cell_eq,Measure.volume_eq_prod,
    ← Measure.prod_restrict,integral_prod]
  · have he (x : ℝ) : (∫ y in Icc (0:ℝ) 1, (U.val (x,y)).1) = vertical U a := by
      rw [parallel_vertical h a x,vertical,intervalIntegral.integral_of_le zero_le_one,
        integral_Icc_eq_integral_Ioc]
    simp only [he]
    simp
  · rw [Measure.prod_restrict,← Measure.volume_eq_prod,← cell_eq]
    exact hi

theorem mean_horizontal (h : U ∈ solenoidalFields) (b : ℝ) :
    (physicalMean U.val).2 = horizontal U b := by
  have hf := PhysicalMean.continuous_integrable U.val (smooth U).continuous
  have hi := hf.snd
  rw [physicalMean_snd _ (smooth U).continuous,cell_eq,Measure.volume_eq_prod,
    ← Measure.prod_restrict,integral_prod_symm]
  · have he (y : ℝ) : (∫ x in Icc (0:ℝ) 1, (U.val (x,y)).2) = horizontal U b := by
      rw [parallel_horizontal h b y,horizontal,intervalIntegral.integral_of_le zero_le_one,
        integral_Icc_eq_integral_Ioc]
    simp only [he]
    simp
  · rw [Measure.prod_restrict,← Measure.volume_eq_prod,← cell_eq]
    exact hi

theorem cuts {O : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ × ℝ}
    (ho : Flat O) (hu : Planar.Interior.TwoDisk.Supported O u) (hr : Represents O u U)
    (a b : ℝ) : vertical U a = 0 ∧ horizontal U b = 0 := by
  rw [← mean_vertical (hr.sol ho hu),← mean_horizontal (hr.sol ho hu),hr.mean ho hu]
  exact ⟨rfl,rfl⟩

/-- No planar lift is part of the hypothesis. -/
theorem disk_cuts {O : Set (ℝ × ℝ)} {z : ℝ × ℝ} {r : ℝ}
    (ho : Flat O) (hr : 0 < r) (hi : closure (Planar.Interior.Shifts.disk z r) ⊆ O)
    (h : U ∈ solenoidalFields)
    (hs : supportedIn U (LocalTorusForcing.toTorus '' Planar.Interior.Shifts.disk z r)) :
    physicalMean U.val = 0 ∧ ∀ a b, vertical U a = 0 ∧ horizontal U b = 0 := by
  obtain ⟨u,hu,he⟩ := ho.unwrap hr hi h hs
  have hu' := hu.mono (subset_closure.trans hi)
  exact ⟨he.mean ho hu',cuts ho hu' he⟩

end SingleControl.PeriodicExtra
