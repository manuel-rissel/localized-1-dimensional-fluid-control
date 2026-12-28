module
public import SingleControl.ForceFloorResponse

/-! # The exact worst-case terminal curl from rest -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {p : Densities c} {S : Response Ω T}
  {R : ℝ} {f : ℕ → Loads Ω T}

/-- Extended nonnegative suprema avoid any boundedness convention for
the response to a general fixed nonzero control. -/
def risk (R : ℝ) (S : Response Ω T) (A : X Ω → ℝ) : ENNReal :=
  ⨅ α : Inputs T, ⨆ F : {F : Loads Ω T // loadNorm F ≤ R},
    ENNReal.ofReal (A (S α 0 F.val))

theorem lower (hν : 0 < ν) (hf : ∀ n, loadNorm (f n) = R) (A : X Ω → ℝ)
    (ha : ∀ y, 0 ≤ A y)
    (hl : ∀ α, Tendsto (fun n => A (S α 0 (f n)) ^ 2) atTop
      (𝓝 (A (S α 0 (calm Ω T))^2 + R^2/(2*ν)))) :
    ENNReal.ofReal (R / Real.sqrt (2*ν)) ≤ risk R S A := by
  apply le_iInf
  intro α
  let y := A (S α 0 (calm Ω T))^2 + R^2/(2*ν)
  have hy : R / Real.sqrt (2*ν) ≤ Real.sqrt y := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h : Tendsto (fun n => A (S α 0 (f n))) atTop (𝓝 (Real.sqrt y)) := by
    simpa only [Real.sqrt_sq (ha _)] using (hl α).sqrt
  refine (ENNReal.ofReal_le_ofReal hy).trans
    (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp h) ?_)
  filter_upwards with n
  exact le_iSup (fun F : {F : Loads Ω T // loadNorm F ≤ R} =>
    ENNReal.ofReal (A (S α 0 F.val))) ⟨f n,(hf n).le⟩

theorem upper_point (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R)
    (h : FreeAtRest p ν S) (F : Loads Ω T) (hF : loadNorm F ≤ R) :
    ‖curl Ω (S (silent T) 0 F)‖ ≤ R / Real.sqrt (2*ν) := by
  have hv := h F
  rw [← map_zero (val Ω)] at hv
  obtain ⟨a,q,hq⟩ := free_end_path dom hν hT (load_mem F) hv
  have hu := sharp dom hν hT.le (load_mem F) q
  rw [hq,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,
    integral_Icc_eq_integral_Ioo,← Reset.cost,← load_sq F] at hu
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by positivity),div_eq_inv_mul]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ loadNorm F from norm_nonneg _) hF 2) (by positivity))

theorem minimax (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R)
    (hf : ∀ n, loadNorm (f n) = R) (h : FreeAtRest p ν S) (hi : Increase ν R S f) :
    risk R S (fun y => ‖curl Ω y‖) = ENNReal.ofReal (R / Real.sqrt (2*ν)) ∧
    ENNReal.ofReal (R / Real.sqrt (2*ν)) ≤ risk R S (fun y => ‖y‖) := by
  have hl (α : Inputs T) := hi α 0 (calm Ω T) 0
  simp only [calm_plus,sub_zero] at hl
  refine ⟨le_antisymm ?_ (lower hν hf _ (fun _ => norm_nonneg _) (fun α => (hl α).2)),
    lower hν hf _ (fun _ => norm_nonneg _) (fun α => (hl α).1)⟩
  apply iInf_le_of_le (silent T)
  apply iSup_le
  intro F
  exact ENNReal.ofReal_le_ofReal (upper_point dom hν hT hR h F.val F.property)

end SingleControl.ForceFloor
