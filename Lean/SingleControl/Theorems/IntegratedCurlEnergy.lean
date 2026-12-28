module
public import SingleControl.Theorems.IntegratedCurlViscosity
import Mathlib.Tactic.Positivity

/-! # Energy stability with varying viscosity -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset LocalizedBoundary.EnergyVelocity
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem agrees : (u.U-v.U) =ᵐ[τ] fun t => val Ω ((u.w-v.w) t) := by
  filter_upwards [u.agrees,v.agrees] with t hu hv
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,hu,hv]

private theorem modes (dom : Domain Ω Γ) (m : DirichletModes Ω) (l : VelocityInterpolation Ω K)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) (i : m.ι) :
    ⟪(m.velocity i).val,(u.U-v.U) t⟫_ℝ =
      dom.coeff m (x-y) (velocityRHS l ν F u.w - velocityRHS l μ G v.w) i t := by
  have hi {z : H Ω} {P : ℝ → H Ω} {σ : ℝ} (w : EnergyVelocity Ω σ T z P)
      (hp : MemLp P 2 τ) :
      IntervalIntegrable (fun r => velocityRHS l σ P w.w r (dom.modeJet m i)) volume 0 t := by
    have hc : IntegrableOn (fun r => velocityRHS l σ P w.w r (dom.modeJet m i)) (Icc 0 T) :=
      (dom.mode_load_memLp m _ (w.dual l hp) i).integrable (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hc.mono_set (Icc_subset_Icc_right ht.2))
  rw [Domain.coeff,Pi.sub_apply,inner_sub_right,inner_sub_right,← dom.modeJet_val,
    u.equation l t ht,v.equation l t ht]
  simp only [Pi.sub_apply,sub_apply]
  rw [intervalIntegral.integral_sub (hi u hf) (hi v hg)]
  abel

theorem energy_identity (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, ‖(u.U-v.U) t‖^2 = ‖x-y‖^2 + 2 * ∫ r in (0:ℝ)..t,
      (velocityRHS l ν F u.w - velocityRHS l μ G v.w) r (u.w r-v.w r) := by
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : (u.U-v.U) s ∈ Solenoidal Ω :=
    (Solenoidal Ω).sub_mem (u.tangent s hs) (v.tangent s hs)
  have hx := (Solenoidal Ω).sub_mem (u.datum hT) (v.datum hT)
  have hd := dual_sub (E := X Ω) (u.dual l hf) (v.dual l hg)
  exact dom.trajectory_power m (x-y) hx (u.w-v.w)
    (velocityRHS l ν F u.w - velocityRHS l μ G v.w) hd (u.energy.sub v.energy)
    (u.U-v.U) hz agrees (modes dom m l hf hg)

theorem energy_comparison (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hκ : 0 < κ) (hν : κ ≤ ν) (hf : MemLp F 2 τ) (hg : MemLp G 2 τ)
    (ht : t ∈ Icc 0 T) :
    ‖(u.U-v.U) t‖^2 + κ/2 * (∫ r in (0:ℝ)..t, ‖curl Ω (u.w r-v.w r)‖^2) ≤
      Real.exp (∫ r in (0:ℝ)..t, 1 + (4*K^2/κ)*‖v.w r‖^2) *
        (‖x-y‖^2 + ∫ r in (0:ℝ)..T,
          ‖F r-G r‖^2 + (κ/2)⁻¹ * (ν-μ)^2 * ‖curl Ω (v.w r)‖^2) := by
  have hT := ht.1.trans ht.2
  let D := velocityRHS l ν F u.w - velocityRHS l μ G v.w
  let A (r : ℝ) := 1 + (4*K^2/κ)*‖v.w r‖^2
  let d (r : ℝ) := ‖curl Ω (u.w r-v.w r)‖^2
  let q (r : ℝ) := ‖(u.U-v.U) r‖^2 + κ/2 * ∫ s in (0:ℝ)..r, d s
  have hd := dual_sub (E := X Ω) (u.dual l hf) (v.dual l hg)
  have hw := u.energy.sub v.energy
  have ha : IntegrableOn A (Icc 0 T) :=
    (integrable_const 1).add ((v.energy.integrable_norm_pow (by norm_num)).const_mul _)
  have ha₀ (r : ℝ) : 0 ≤ A r := by unfold A; positivity
  have hi : IntegrableOn d (Icc 0 T) :=
    ((curl Ω).comp_memLp' hw).integrable_norm_pow (by norm_num)
  have hq : ContinuousOn q (Icc 0 T) := by
    have hc : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, d s) (Icc 0 T) := by
      rw [← uIcc_of_le hT] at hi ⊢
      exact intervalIntegral.continuousOn_primitive_interval hi
    exact ((u.continuous.sub v.continuous).norm.pow 2).add (continuousOn_const.mul hc)
  have he := energy_identity (u := u) (v := v) dom l hf hg hT
  have hf₀ : IntegrableOn (fun r => ‖F r-G r‖^2) (Icc 0 T) :=
    (hf.sub hg).integrable_norm_pow (by norm_num)
  have hg₀ : IntegrableOn (fun r => ‖curl Ω (v.w r)‖^2) (Icc 0 T) :=
    ((curl Ω).comp_memLp' v.energy).integrable_norm_pow (by norm_num)
  refine forced_comparison (ν := κ/2) (c := ‖x-y‖^2) (p := fun r => D r (u.w r-v.w r))
    (f := fun r => ‖F r-G r‖^2 + (κ/2)⁻¹ * (ν-μ)^2 * ‖curl Ω (v.w r)‖^2)
    hq ha ha₀ (power_integrable hd hw) hi (hf₀.add (hg₀.const_mul _))
    (fun _ => by positivity) (fun s hs => congrArg (· + κ/2 * ∫ r in (0:ℝ)..s, d r)
      (he s hs)) ?_ t ht
  filter_upwards [agrees (u := u) (v := v),ae_restrict_mem measurableSet_Icc] with r hr hrt
  have hn : 0 ≤ ∫ s in (0:ℝ)..r, d s :=
    intervalIntegral.integral_nonneg hrt.1 (fun _ _ => sq_nonneg _)
  dsimp only [q]
  rw [hr]
  exact (velocity_power dom l hκ hν μ F G u.w v.w r).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (half_pos hκ).le hn)) (ha₀ r)))

end SingleControl.Theorems.IntegratedCurl
