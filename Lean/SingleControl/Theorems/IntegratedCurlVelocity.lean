module
public import SingleControl.Theorems.IntegratedCurlRegular
import Mathlib.Tactic.Positivity

/-! # The kinetic and energy-space estimates at arbitrary starting time -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}

/-- This form starts both energy solutions at a, with no prior history. -/
theorem well_diff_from_start (dom : Domain Ω Γ) (hκ : 0 < κ) (H₀ : ℝ)
    (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {T ν μ a : ℝ}, 0 ≤ a → a < T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} (v : EnergyVelocity Ω μ (T-a) y (fun t => G (a+t))),
      MemLp G 2 (volume.restrict (Icc a T)) → ‖y‖^2 ≤ E → (∫ r in Icc a T, ‖G r‖^2) ≤ R →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν (T-a) x (fun t => F (a+t))),
      MemLp F 2 (volume.restrict (Icc a T)) →
      (⨆ t : Icc a T, ‖u.U (t.val-a)-v.U (t.val-a)‖^2) +
        (∫ t in Icc a T, ‖u.w (t-a)-v.w (t-a)‖^2) ≤
        C * (‖x-y‖^2 + (∫ r in Icc a T, ‖F r-G r‖^2) + |ν-μ|^2) := by
  obtain ⟨C,hC,h⟩ := energy_stability dom hκ H₀ hE hR
  refine ⟨C,hC,?_⟩
  intro T ν μ a ha hat hH hν hμ y G v hg hy hr x F u hf
  have hG : cost (fun r => G (a+r)) 0 (T-a) ≤ R := by
    rw [shifted_cost G hat.le,cost,← integral_Icc_eq_integral_Ioo]
    exact hr
  have hτ := EnergyVelocity.restart_measure a T
  have he := h (sub_pos.mpr hat) ((sub_le_self _ ha).trans hH) hν hμ v
    (hg.comp_measurePreserving hτ) hy hG u (hf.comp_measurePreserving hτ)
  rw [penalty_shift _ _ F G hat.le,cost,← integral_Icc_eq_integral_Ioo] at he
  have hs := sup_shift (fun t => ‖u.U t-v.U t‖^2) a a T
  have hi := integral_shift (fun t => ‖u.w t-v.w t‖^2) a hat.le
  rw [sub_self] at hs hi
  rw [hs,hi,sq_abs]
  exact he

private def zeroFlow (Ω : Set Plane) (ν T : ℝ) :
    EnergyVelocity Ω ν T 0 (fun _ => 0) where
  U := fun _ => 0
  w := fun _ => 0
  continuous := continuousOn_const
  initial := rfl
  tangent := fun _ _ => (Solenoidal Ω).zero_mem
  energy := memLp_const _
  agrees := Eventually.of_forall fun _ => (map_zero _).symm
  equation := by
    intro K l t ht z
    have he : convectionForm l 0 0 z = 0 := by
      have h := convectionForm_add_left l 0 0 0 z
      rw [zero_add] at h
      linarith
    simp [velocityRHS_apply,he]

/-- The energy norm is bounded by a universal multiple of the data
norm, with no size restriction on either the force or the initial state. -/
theorem well_energy (dom : Domain Ω Γ) (hκ : 0 < κ) (H₀ : ℝ) :
    ∃ C ≥ 0, ∀ {T ν a : ℝ}, 0 ≤ a → a < T → T ≤ H₀ → κ ≤ ν →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν (T-a) x (fun t => F (a+t))),
      MemLp F 2 (volume.restrict (Icc a T)) →
      (⨆ t : Icc a T, ‖u.U (t.val-a)‖^2) + (∫ t in Icc a T, ‖u.w (t-a)‖^2) ≤
        C * (‖x‖^2 + ∫ r in Icc a T, ‖F r‖^2) := by
  obtain ⟨C,hC,h⟩ := well_diff_from_start dom hκ H₀ (le_refl 0) (le_refl 0)
  refine ⟨C,hC,?_⟩
  intro T ν a ha hat hH hν x F u hf
  have h₀ := h ha hat hH hν hν (G := fun _ => 0) (zeroFlow Ω ν (T-a))
    (memLp_const _) (by simp) (by simp) u hf
  simpa only [zeroFlow,sub_zero,sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero] using h₀

end SingleControl.Theorems.IntegratedCurl
