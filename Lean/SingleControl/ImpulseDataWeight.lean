module
public import SingleControl.ImpulseDataDrift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the actual normalized slot sums -/
@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough SingleControl.ImpulseGeneral
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open scoped ContDiff InnerProductSpace
variable {A E Γ Ω : Set Plane} {B J K T h γ δ t : ℝ}
  {κ : Type} [Fintype κ] {m : ℕ} {p : κ × Fin m → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
  {r : Raw dom Y V₀ T γ h B p l G P}
  {η : Type} [Fintype η] {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]

def weight (c : Cells T h p) (u : κ × Fin m → ℝ) (t : ℝ) :=
  ∑ i, (c.interval i.1).indicator (fun _ => u i) t

theorem weight_bound (c : Cells T h p) {u : κ × Fin m → ℝ} {R : ℝ}
    (hr : 0 ≤ R) (hu : ∀ i, |u i| ≤ R) (t : ℝ) : |weight c u t| ≤ m * R := by
  classical
  unfold weight
  rw [Fintype.sum_prod_type]
  by_cases ht : ∃ k, t ∈ c.interval k
  · obtain ⟨k,hk⟩ := ht
    rw [Finset.sum_eq_single k]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [indicator_of_mem hk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu (k,j)))
    · intro i _ hi
      exact Finset.sum_eq_zero fun _ _ => indicator_of_notMem
        (fun h => Set.disjoint_left.mp (c.disjoint hi) h hk) _
    · simp
  push Not at ht
  simp only [indicator_of_notMem (ht _),Finset.sum_const_zero,abs_zero]
  exact mul_nonneg (by positivity) hr

theorem pulse_weight (r : Raw dom Y V₀ T γ h B p l G P) (i : κ × Fin m) :
    |meanPulse p r.σ h i| ≤ B ^ 2 := by
  have hh := r.schedule.step
  rw [meanPulse,abs_div,abs_of_pos hh,div_le_iff₀ hh,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((signal_budget (r.path i).drift).trans
    ((mul_le_mul_of_nonneg_left (r.radius i) r.bg.positive).trans_eq (by ring)))

end SingleControl.ImpulseData

