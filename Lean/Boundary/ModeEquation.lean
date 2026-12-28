module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.ModeSystem

/-!
# Integrated velocity-mode equations

The weak finite-dimensional equation is tested with the coefficient
vector representing a retained velocity mode. All time-dependent
pairings agree almost everywhere with the corresponding L² functions.
Restriction to each integration interval then preserves the equation.
-/

@[expose] public noncomputable section

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter FlowAnalysis.FiniteGalerkinODE
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K ν T E : ℝ} {h : Domain Ω Γ} {m : DirichletModes Ω}
  {l : VelocityInterpolation Ω K} {s : Finset m.ι} {μ : Measure ℝ}

set_option maxHeartbeats 1800000 in
/-- The right-hand side of each modal equation is the sum of the
external force pairing and the two signed spatial forms. -/
theorem Domain.modalRHS_ae (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ)
    (F : Lp (H Ω) 2 μ) (i : m.ι) (U : Lp (X Ω) 2 μ)
    (hE : ∀ᵐ t ∂μ, ‖val Ω (U t)‖ ≤ E) :
    ⇑(h.modalRHS m l ν F i U hE) =ᵐ[μ] fun t =>
      -(ν * ⟪curl Ω (h.modeJet m i), curl Ω (U t)⟫_ℝ) -
        convectionForm l (U t) (U t) (h.modeJet m i) + ⟪(m.velocity i).val, F t⟫_ℝ := by
  let v := h.modeJet m i
  let B (j : Fin 2) := (innerSL ℝ (v.val j.succ)).compLpL 2 μ (l.stress j U hE)
  have hB (j : Fin 2) : ∀ᵐ t ∂μ, B j t = ⟪v.val j.succ, l.row j (U t) (U t)⟫_ℝ := by
    filter_upwards [(innerSL ℝ (v.val j.succ)).coeFn_compLpL (l.stress j U hE),
      (l.stress_mem j U hE).coeFn_toLp] with t ht hs
    unfold B
    rw [ht, VelocityInterpolation.stress, hs]
    rfl
  have hsum : ∀ᵐ t ∂μ, (∑ j : Fin 2, B j) t =
      ∑ j : Fin 2, ⟪v.val j.succ, l.row j (U t) (U t)⟫_ℝ := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ B,
      Finset.univ.eventually_all.mpr (fun j _ => hB j)] with t ht hb
    rw [ht, Finset.sum_apply]
    exact Finset.sum_congr rfl hb
  let A := (innerSL ℝ (m.velocity i).val).compLpL 2 μ F
  let D := (innerSL ℝ (curl Ω v)).compLpL 2 μ ((curl Ω).compLpL 2 μ U)
  have hD : ∀ᵐ t ∂μ, D t = ⟪curl Ω v,curl Ω (U t)⟫_ℝ := by
    filter_upwards [(innerSL ℝ (curl Ω v)).coeFn_compLpL ((curl Ω).compLpL 2 μ U),
      (curl Ω).coeFn_compLpL U] with t ht hc
    unfold D
    rw [ht,hc]
    rfl
  have hA : ∀ᵐ t ∂μ, A t = ⟪(m.velocity i).val,F t⟫_ℝ :=
    (innerSL ℝ (m.velocity i).val).coeFn_compLpL F
  filter_upwards [Lp.coeFn_sub (A + ∑ j : Fin 2, B j) (ν • D),
    Lp.coeFn_add A (∑ j : Fin 2, B j), Lp.coeFn_smul ν D, hsum, hD, hA]
      with t ht ha hd hs hv hf
  change (A + (∑ j : Fin 2, B j) - ν • D) t =
    -(ν * ⟪curl Ω v,curl Ω (U t)⟫_ℝ) - convectionForm l (U t) (U t) v +
      ⟪(m.velocity i).val,F t⟫_ℝ
  rw [ht, Pi.sub_apply, ha, Pi.add_apply, hd, Pi.smul_apply, hs, hv, hf,
    smul_eq_mul, convectionForm]
  abel

namespace ModeSystem
variable (A : ModeSystem h m l ν s)
local notation "τ" => (volume.restrict (Icc (0:ℝ) T))

set_option maxHeartbeats 1800000 in
/-- A finite energy solution, viewed in physical space, satisfies all
projected equations with the original initial datum and external force.
The scalar coefficients of omitted modes vanish. -/
theorem integrated (x : H Ω) (F : Lp (H Ω) 2 τ)
    (u : (A.system.projected A.j x F).EnergySolution T)
    (U : Lp (X Ω) 2 τ) (hU : ⇑U =ᵐ[τ] fun t => A.jet (u.u t))
    (hE : ∀ᵐ t ∂τ, ‖val Ω (U t)‖ ≤ E) :
    ∀ i, (i ∈ s →
      ⇑(m.timeCoefficient i U) =ᵐ[τ] fun t => ⟪(m.velocity i).val,x⟫_ℝ +
        ∫ r in (0:ℝ)..t, h.modalRHS m l ν F i U hE r) ∧
      (i ∉ s → m.timeCoefficient i U = 0) := by
  intro i
  have hc : ∀ᵐ t ∂τ, m.timeCoefficient i U t = ⟪(m.velocity i).val,A.j (u.u t)⟫_ℝ := by
    filter_upwards [(innerSL ℝ (m.velocity i).val).coeFn_compLpL ((val Ω).compLpL 2 τ U),
      (val Ω).coeFn_compLpL U, hU] with t ht hv hu
    rw [DirichletModes.timeCoefficient,ht,hv,hu,A.value]
    rfl
  constructor
  · intro hi
    obtain ⟨w, hw⟩ := A.contains i hi
    have hj : A.j w = (m.velocity i).val := by rw [← A.value,hw,h.modeJet_val]
    have he : (fun t => -A.system.diffusion (u.u t) w -
        A.system.convection (u.u t) (u.u t) w + ⟪A.j w,F t⟫_ℝ) =ᵐ[τ]
          ⇑(h.modalRHS m l ν F i U hE) := by
      filter_upwards [h.modalRHS_ae m l ν F i U hE, hU] with t ht hu
      rw [ht,A.diffusion,A.convection,hw,hj,hu]
    filter_upwards [hc,ae_restrict_mem measurableSet_Icc] with t ht hT
    rw [ht,← hj,A.system.projected_test A.j x F u w hT]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    apply he.filter_mono
    apply ae_mono
    apply Measure.restrict_mono_set
    rw [uIoc_of_le hT.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hT.2)
  · intro hi
    apply Lp.ext
    filter_upwards [hc,Lp.coeFn_zero ℝ 2 τ] with t ht hz
    rw [ht,A.omitted i hi,hz]
    rfl

end ModeSystem
end LocalizedBoundary
