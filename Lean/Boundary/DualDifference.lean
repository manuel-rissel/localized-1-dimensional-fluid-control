module
public import Boundary.EnergyVelocity
public import Boundary.SpectralPower

/-! # Modal equations for the difference of two energy velocities -/

@[expose] public noncomputable section
namespace LocalizedBoundary.EnergyVelocity
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K ν T : ℝ} {x y : H Ω} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem difference_agrees {G : ℝ → H Ω} (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y G) :
    (a.U - b.U) =ᵐ[τ] fun t => val Ω ((a.w - b.w) t) := by
  filter_upwards [a.agrees, b.agrees] with t ha hb
  rw [Pi.sub_apply, Pi.sub_apply, map_sub, ha, hb]

/-- Subtract the two integrated mode equations at the same time. -/
theorem difference_mode_forces {G : ℝ → H Ω} (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y G)
    (h : Domain Ω Γ) (m : DirichletModes Ω) (l : VelocityInterpolation Ω K)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) (i : m.ι) :
    ⟪(m.velocity i).val, (a.U - b.U) t⟫_ℝ =
      h.coeff m (x - y) (velocityRHS l ν F a.w - velocityRHS l ν G b.w) i t := by
  have hi {u : H Ω} {P : ℝ → H Ω} (c : EnergyVelocity Ω ν T u P) (hp : MemLp P 2 τ) :
      IntervalIntegrable (fun r => velocityRHS l ν P c.w r (h.modeJet m i)) volume 0 t := by
    have hc : IntegrableOn (fun r => velocityRHS l ν P c.w r (h.modeJet m i)) (Icc 0 T) :=
      (h.mode_load_memLp m _ (c.dual l hp) i).integrable (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hc.mono_set (Icc_subset_Icc_right ht.2))
  rw [Domain.coeff, Pi.sub_apply, inner_sub_right, inner_sub_right, ← h.modeJet_val,
    a.equation l t ht, b.equation l t ht]
  simp only [Pi.sub_apply, sub_apply]
  rw [intervalIntegral.integral_sub (hi a hf) (hi b hg)]
  abel

/-- Subtract the two integrated mode equations with the same force. -/
theorem difference_mode (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y F)
    (h : Domain Ω Γ) (m : DirichletModes Ω) (l : VelocityInterpolation Ω K)
    (hf : MemLp F 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) (i : m.ι) :
    ⟪(m.velocity i).val, (a.U - b.U) t⟫_ℝ =
      h.coeff m (x - y) (velocityRHS l ν F a.w - velocityRHS l ν F b.w) i t :=
  a.difference_mode_forces b h m l hf hf t ht i

end LocalizedBoundary.EnergyVelocity
