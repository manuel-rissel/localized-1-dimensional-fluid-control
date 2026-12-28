module

public import Planar.InteriorProof.Convection
public import Boundary.RadialEstimate
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Averaging the reconstructed velocity

The point functional on loads supported outside a ball is represented
by an L² test on the whole domain. Only streams harmonic on the ball
are evaluated at its centre.
-/
@[expose] public noncomputable section
namespace Planar.Interior
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {x : Plane} {r : ℝ}

private theorem shift_ball {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) {y : Plane}
    (hy : y ∈ closedBall (0:Plane) 1) : x + s • y ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs]
  have : ‖y‖ ≤ 1 := by simpa [mem_closedBall] using hy
  exact (mul_le_of_le_one_right hs this).trans hsr

private theorem density_for_mean (hr : 0 < r) (hb : closedBall x r ⊆ Ω)
    {χ : Plane → ℝ} (hχ : RadialWeight χ) :
    ∃ b : Scalar Ω, ∀ (f : Plane → ℝ), (∫ y in Ω, b y * f y) =
      ∫ y, χ y * f (x + r • y) := by
  let c := (r ^ Module.finrank ℝ Plane)⁻¹
  let g := fun y : Plane => c * χ (r⁻¹ • (y-x))
  have hg : Continuous g := by
    unfold g
    have := hχ.smooth.continuous
    fun_prop
  have hsg : Function.support g ⊆ closedBall x r := by
    intro y hy
    have hn : r⁻¹ • (y-x) ∈ Function.support χ := by
      intro hz
      exact hy (by simp [g,hz])
    have h := shift_ball (x := x) hr.le le_rfl (hχ.support (subset_tsupport _ hn))
    simpa [smul_inv_smul₀ hr.ne'] using h
  have hc := (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport g)
    (closure_minimal hsg isClosed_closedBall)
  have hm : MemLp g 2 (volume.restrict Ω) := hg.memLp_of_hasCompactSupport hc
  refine ⟨hm.toLp g,fun f => ?_⟩
  calc
    _ = ∫ y in Ω, g y * f y := integral_congr_ae (by
      filter_upwards [hm.coeFn_toLp] with y hy using congrArg (· * f y) hy)
    _ = ∫ y, g y * f y := setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro y hy
      rw [show g y = 0 from not_ne_iff.mp (fun h => hy (hb (hsg h))),zero_mul])
    _ = _ := by
      have ha := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
        (fun z => χ (r⁻¹ • z) * f (x + z)) r (hR := hr.le)
      rw [← integral_add_left_eq_self (fun y => g y * f y) x]
      simpa only [g,c,add_sub_cancel_left,inv_smul_smul₀ hr.ne',mul_assoc,
        integral_const_mul,smul_eq_mul] using ha.symm

theorem averaged_field (dom : Domain Ω Γ) (hr : 0 < r) (hb : closedBall x r ⊆ Ω) :
    ∃ A : Scalar Ω →L[ℝ] Plane, ∀ {v : Plane → ℝ} {z : Scalar Ω}, ContDiff ℝ ∞ v →
      (∀ y ∈ closedBall x r, planarLap v y = 0) →
      ⇑(val Ω (reconstruction dom.curl_bijective z)) =ᵐ[volume.restrict Ω] turn ∘ gradient v →
      A z = Extension.field v x := by
  obtain ⟨χ,hχ⟩ := radial_weight
  obtain ⟨b,hb'⟩ := density_for_mean hr hb hχ
  let P := (val Ω).comp (reconstruction dom.curl_bijective).toContinuousLinearMap
  let a := fun j => (innerSL ℝ b).comp ((component Ω j).comp P)
  refine ⟨(a 0).prod (a 1),?_⟩
  intro v z hv hl he
  have avg (j : Fin 2) :
      a j z = ∫ y, χ y * (turn (gradient v (x + r • y)) j) := by
    rw [← hb' (fun y => turn (gradient v y) j)]
    change ⟪b,component Ω j (P z)⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [component_ae Ω j (P z),he] with y hy hy'
    change P z y = _ at hy'
    rw [hy,hy',Real.inner_apply]
    rfl
  have mean (j : Fin 2) : radialMean χ v x j r = fderiv ℝ v x (axis j) := by
    have ho := hχ.oscillation hv x j (B := 0) hr (by
      intro s hs y hy
      simp [hl _ (shift_ball hs.1.le hs.2.le hy)])
    rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at ho
    exact ho
  change (a 0 z,a 1 z) = _
  rw [avg,avg]
  simp only [turn_zero,turn_one,gradient_one,gradient_zero,mul_neg,integral_neg]
  exact Prod.ext (congrArg Neg.neg (mean 1)) (mean 0)

end Planar.Interior
