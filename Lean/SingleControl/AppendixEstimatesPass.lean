module
public import SingleControl.AppendixEstimatesRough
public import SingleControl.DriftCompare

/-! The penetration estimate with the actual L² in time, L∞ in space drift. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Wall.Kinetic SingleControl.DriftCompare SingleControl.AppendixWall
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {φ : Plane → ℝ} {x : Plane}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
local notation "μ" => volume.restrict Ω

variable {U : ℝ → Lp Vec ⊤ (volume.restrict Ω)} {V : ℝ → H Ω}

theorem multiplier_le (u : Lp Vec ⊤ μ) : ‖bounded Ω u‖ ≤ ‖u‖ := by
  let B : Vec →L[ℝ] ℝ →L[ℝ] Vec := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hh : ‖B‖ ≤ 1 := by
    refine B.opNorm_le_bound zero_le_one (fun v => ?_)
    refine (B v).opNorm_le_bound (by positivity) (fun t => ?_)
    change ‖t • v‖ ≤ 1 * ‖v‖ * ‖t‖
    rw [norm_smul,one_mul,mul_comm]
  have h : ‖bounded Ω‖ ≤ 1 := B.norm_holderL_le.trans hh
  exact ((bounded Ω).le_opNorm u).trans ((mul_le_mul_of_nonneg_right h
    (norm_nonneg u)).trans_eq (one_mul _))

theorem path (hu : MemLp U 2 τ) (he : ∀ᵐ t ∂τ, ⇑(U t) =ᵐ[μ] ⇑(V t))
    (hs : ∀ᵐ t ∂τ, Sol (V t))
    (hc : ContinuousOn z (Icc 0 S)) (hg : ∀ᵐ t ∂τ, Interior (z t) (W t))
    (hw : MemLp W 2 τ) (hq : Equation κ S V z W 0) :
    Path κ S (fun t => bounded Ω (U t)) z W := by
  have hd := (bounded Ω).comp_memLp' hu
  refine ⟨hc,hg,hw,?_,hd,?_⟩
  · filter_upwards [he,hs] with t ht ht'
    exact ⟨V t,bounded_product ht,ht'⟩
  intro q t ht
  obtain ⟨A,hA,ha⟩ := hq
  let B := fun r => bounded Ω (U r) (z r) - κ • W r
  have hb : MemLp B 2 τ := (drift_memLp hd hc).sub (hw.const_smul κ)
  have hi : IntervalIntegrable B volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set (hb.integrable (by norm_num)) (Icc_subset_Icc_right ht.2))
  refine (ha q t ht).trans (Eq.trans ?_
    ((innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi))
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  apply ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  filter_upwards [he,hA] with r he' hr
  have heq : A r = bounded Ω (U r) (z r) :=
    Lp.ext (hr.trans (bounded_product he' (z r)).symm)
  rw [heq,Pi.zero_apply,inner_zero_right,add_zero]
  rfl

theorem penetration {c : ℝ} (dom : Domain Ω Γ) (hk : 0 < κ) (hS : 0 ≤ S)
    (hu : MemLp U 2 τ) (he : ∀ᵐ t ∂τ, ⇑(U t) =ᵐ[μ] ⇑(V t)) (hs : ∀ᵐ t ∂τ, Sol (V t))
    (hc : ContinuousOn z (Icc 0 S)) (hg : ∀ᵐ t ∂τ, Interior (z t) (W t))
    (hw : MemLp W 2 τ) (hq : Equation κ S V z W 0) (hz : z 0 = 0) (hM : 0 ≤ M)
    (hf : ∀ᵐ t ∂τ, TraceLE (z t) (cap x R M) ∧ TraceLE (-z t) (cap x R M))
    (hρ : 0 < ρ) (hd : κ*S ≤ ρ^2) (hD : (∫ t in (0:ℝ)..S, ‖U t‖) ≤ C*ρ)
    (hx : x ∈ Ω) (hp : PointValue (z S) x c) :
    |c| ≤ 4*M * Real.exp (1+C-R/(2*ρ)) := by
  have p := path hu he hs hc hg hw hq
  refine pass_barrier dom p hk hS hz hM hf hρ hd (le_trans ?_ hD) hx hp
  apply intervalIntegral.integral_mono_on hS
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
      (p.bound.norm.integrable (by norm_num))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
      (hu.norm.integrable (by norm_num))
  exact fun t _ => multiplier_le (U t)

end SingleControl.AppendixEstimates.Passage
