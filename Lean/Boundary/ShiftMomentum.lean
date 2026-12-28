module
public import Boundary.IntervalForce
public import Boundary.EnergyMomentum
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The momentum identity on the final free interval

A test supported strictly between T − d and T pulls back to a test
supported strictly between zero and d. Its time derivative translates
without a factor, and the body force is evaluated at physical time.
-/

@[expose] public section
namespace LocalizedBoundary.EnergyVelocity
open Set Spatial MeasureTheory Free

variable {Ω Γ : Set Plane} {ν T d : ℝ} {x : H Ω} {F : ℝ → H Ω}

theorem shift_momentum (a : EnergyVelocity Ω ν d x (fun t => F (T-d+t)))
    (h : Domain Ω Γ) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hd : 0 ≤ d) (hdT : d ≤ T)
    (φ : Plane → Vec) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hdiv : ∀ x, divergence φ x = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Ioo (T-d) T) :
    (∫ t in Ioo (T-d) T, ∫ y in Ω, residual ν (a.U (t-(T-d)))
      ⟨(a.w (t-(T-d))).val,(a.w (t-(T-d))).property.1⟩ (F t) φ χ t y) = 0 := by
  let ψ := fun r => χ (T-d+r)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ.comp (contDiff_const.add contDiff_id)
  have hkψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addLeft (T-d))
  have hsψ : tsupport ψ ⊆ Ioo 0 d := by
    have ht : tsupport ψ ⊆ (fun r => T-d+r) ⁻¹' tsupport χ :=
      closure_minimal (fun _ h' => subset_tsupport χ h')
        ((isClosed_tsupport χ).preimage (continuous_const.add continuous_id))
    intro r hr
    obtain ⟨hl,hu⟩ := hχs (ht hr)
    constructor <;> linarith
  have hm := (a.momentum h (shift_force hf hd hdT) φ hφ hk hs hdiv ψ hψ hkψ hsψ).2.2
  let R (t : ℝ) := ∫ y in Ω, residual ν (a.U (t-(T-d)))
    ⟨(a.w (t-(T-d))).val,(a.w (t-(T-d))).property.1⟩ (F t) φ χ t y
  have ht : (∫ s in (0:ℝ)..d, R (T-d+s)) = ∫ t in T-d..T, R t := by
    simpa only [fastTime,one_mul] using fastTime_integral T d 1 R
  change (∫ t in Ioo (T-d) T, R t) = 0
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (sub_le_self T hd),
    ← ht,intervalIntegral.integral_of_le hd,integral_Ioc_eq_integral_Ioo]
  simpa only [R,ψ,Spatial.residual,deriv_comp_const_add,add_sub_cancel_left] using hm

end LocalizedBoundary.EnergyVelocity
