module

public import SingleControl.PulseFluxTest
public import SingleControl.PulseAuxiliaryLimit
import Mathlib.Tactic.Positivity

/-!
# Vanishing of the extra ordinary flux

With a fixed spatial drift, the entire tested extra flux disappears.
The nonlinear term uses its L¹ bound. The signed drift uses the
cancellation argument for the scalar spatial test.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Auxiliary
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {A Γ : Set Plane} {I : ℕ → Type*} [∀ n, Fintype (I n)]
  {p : ∀ n, I n → Slot} {T Δ C R L : ℝ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)} {ρ : ℝ → ℝ}

theorem flux_vanishes (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (hT : 0 ≤ T) (hh : Tendsto h atTop (𝓝 0))
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hW : ∀ n, (q n).W = (q 0).W)
    (hr : Continuous ρ) (hr' : ∀ t ∈ Icc 0 T, |ρ t| ≤ R)
    (hl : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → |ρ y - ρ x| ≤ L * (y-x))
    (G : H (interior A)) :
    Tendsto (fun n => (q n).testedFlux ρ G) atTop (𝓝 0) := by
  have hC := (q 0).weights.factor
  obtain ⟨ξ,hξ⟩ := Flux.scalar_test hC (q 0).driftBound G
  have hd := drift_vanishes q hT hh hs hr hr' hl ξ
  have hR := (abs_nonneg _).trans (hr' 0 (left_mem_Icc.mpr hT))
  let M := R*‖G‖
  have hM : 0 ≤ M := mul_nonneg hR (norm_nonneg _)
  have he : Tendsto (fun n => C*(C*(3*C))*√√(C*h n)*M) atTop (𝓝 0) := by
    simpa using ((((hh.const_mul C).sqrt).sqrt).const_mul (C*(C*(3*C)))).mul_const M
  have hres : Tendsto (fun n => (q n).testedFlux ρ G - drift T (p n) ρ (Z n) ξ)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
    have htest (i : I n) : ∀ᵐ t ∂volume.restrict (Flux.times (p n i).stop (p n i).r),
        ‖ρ t • G‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hr' t (slot_in_time (q n).packed i ht)) (norm_nonneg _)
    rw [(q n).split_flux hT hr hr' (ξ := ξ) (by intro z; rw [hW n,hξ]),
      add_sub_cancel_left,Real.dist_eq,sub_zero]
    exact (Flux.sum_testing (η := fun t => ρ t • G) (q n).weights hC
      (q n).residual hM htest).trans_lt hn
  simpa using hres.add hd

end SingleControl.Pulse.Cartesian.Auxiliary
