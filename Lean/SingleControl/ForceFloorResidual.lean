module
public import SingleControl.ForceFloorReverse
import Mathlib.Tactic.Module

/-! # A short-interval bound for the vorticity left after subtracting the pulse -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {x y : X Ω} {B F : ℝ → H Ω} {c : ℝ}

theorem residual_power (hν : 0 < ν) (D U V W : H Ω) (c : ℝ) :
    2 * ⟪D,(U - V + c • W) - ν • D⟫_ℝ ≤
      (3/(2*ν)) * (‖U‖^2 + ‖V‖^2 + c^2 * ‖W‖^2) := by
  have h : ‖U - V + c • W‖ ≤ ‖U‖ + ‖V‖ + ‖c • W‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have he : ‖c • W‖^2 = c^2 * ‖W‖^2 := by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  refine (sharp_power hν D _).trans ?_
  rw [div_eq_mul_inv,mul_comm (3:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖U‖-‖V‖),sq_nonneg (‖U‖-‖c • W‖),sq_nonneg (‖V‖-‖c • W‖)]

private theorem identity_flux (u v w : X Ω) (D E : H Ω) (G : ℝ → H Ω) (F : H Ω)
    (ν T c t : ℝ) :
    curlFlux ν u D (F + kick ν T c G t) - curlFlux ν v E F -
      c • (-curlFlux ν w (G (T-t)) 0) =
    (advect u (curl Ω u) - advect v (curl Ω v) + c • advect w (curl Ω w)) -
      ν • (D - E - c • G (T-t)) := by
  simp only [curlFlux,map_add,map_zero,kick_turn]
  module

theorem residual (hν : 0 < ν) (hT : 0 ≤ T) (hf : MemLp F 2 τ) (hb : MemLp B 2 τ)
    {a : EnergyVelocity Ω ν T (val Ω x) B} (r : CurlPath a)
    {b : EnergyVelocity Ω ν T (val Ω x) F} (q : CurlPath b)
    {d : EnergyVelocity Ω ν T (val Ω y) (fun _ => 0)} (p : CurlPath d)
    (hB : ∀ᵐ t ∂τ, B t = F t + kick ν T c p.G t) :
    ‖r.z T - q.z T - c • curl Ω y‖^2 ≤ c^2 * ‖p.z T‖^2 +
      (3/(2*ν)) * ((∫ t, ‖wind a t‖^2 ∂τ) + (∫ t, ‖wind b t‖^2 ∂τ) +
        c^2 * (∫ t, ‖wind d t‖^2 ∂τ)) := by
  have i₁ : Integrable (fun t => ‖wind a t‖^2) τ :=
    (wind_mem hb r).integrable_norm_pow (by norm_num)
  have i₂ : Integrable (fun t => ‖wind b t‖^2) τ :=
    (wind_mem hf q).integrable_norm_pow (by norm_num)
  have i₃ : Integrable (fun t => ‖wind d (T-t)‖^2) τ :=
    (rev_mem (wind_mem (memLp_const _) p)).integrable_norm_pow (by norm_num)
  have hp := (rev_flux p.equation p.flux).smul c
  have hA := ((rev_mem p.flux).neg).const_smul c
  have hw := (r.equation.sub q.equation r.flux q.flux).sub hp (r.flux.sub q.flux) hA
  have hG := (r.dissipation.sub q.dissipation).sub ((rev_mem p.dissipation).const_smul c)
  have hz := (r.continuous.sub q.continuous).sub ((rev_continuous p.continuous).const_smul c)
  have hg : ∀ᵐ t ∂τ, DirichletGraph (r.z t - q.z t - c • p.z (T-t))
      (r.G t - q.G t - c • p.G (T-t)) := by
    filter_upwards [r.gradient,q.gradient,rev_preserving.quasiMeasurePreserving.ae p.gradient]
      with t hr hq hp using (hr.sub hq).sub (graph_smul hp c)
  have h := chain_bound hT hz ((r.flux.sub q.flux).sub hA) hG hg hw
    (((i₁.add i₂).add (i₃.const_mul (c^2))).const_mul (3/(2*ν))) (by
      filter_upwards [hB] with t ht
      simp only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,Pi.add_apply,rev,ht,identity_flux]
      exact residual_power hν _ _ _ _ _)
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,rev,sub_zero,sub_self,
    ← r.value 0 (left_mem_Icc.mpr hT) x a.initial.symm,
    ← q.value 0 (left_mem_Icc.mpr hT) x b.initial.symm,
    ← p.value 0 (left_mem_Icc.mpr hT) y d.initial.symm,
    zero_sub,norm_neg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
  rw [integral_const_mul,integral_add (show Integrable (fun t => ‖wind a t‖^2 + ‖wind b t‖^2) τ from i₁.add i₂) (i₃.const_mul _), integral_add i₁ i₂,
    integral_const_mul, rev_integral hT (fun t => ‖wind d t‖^2)] at h
  exact sub_le_iff_le_add'.mp h

end SingleControl.ForceFloor
