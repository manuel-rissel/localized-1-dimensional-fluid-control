module

public import SingleControl.Theorems.AuxiliaryPrimitive
public import FlowAnalysis.RealPoissonUniqueness

/-! # Classical residual after removing an auxiliary force -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior.SmoothReturn
open FlowAnalysis.ViscousProfiles (negativeLaplacian negativeLaplacian_add
  negativeLaplacian_contDiff scalarNegativeLaplacian)
open FlowAnalysis.PhysicalStress (transport)
open FlowAnalysis.CoreTransportSobolev (transport_contDiff)
open FlowAnalysis.RealPoissonUniqueness (scalarNegativeLaplacian_eq_neg_coordinate)
open FlowAnalysis.PlanarHarmonic (coordinateLaplacian)
open scoped ContDiff

variable {w J : Plane → Plane} {x : Plane} {W N ν V : ℝ}

theorem derivative_bound {n : ℕ} (hn : 1 ≤ n) (hw : Through n w x W) :
    ‖fderiv ℝ w x‖ ≤ W := by
  simpa only [norm_iteratedFDeriv_one] using hw 1 hn

theorem transport_bound {m n : ℕ} (hn : 1 ≤ n) (hw : Through m w x W)
    (hJ : Through n J x N) : ‖transport w J x‖ ≤ N * W :=
  ((fderiv ℝ J x).le_opNorm (w x)).trans
    (mul_le_mul (derivative_bound hn hJ) hw.value (norm_nonneg _) hJ.nonneg)

theorem scalar_lap_bound {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hN : Through 2 f x N) : ‖scalarNegativeLaplacian f x‖ ≤ 2 * N := by
  rw [scalarNegativeLaplacian_eq_neg_coordinate _ hf, norm_neg, coordinateLaplacian, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans ?_
    simpa [Fin.prod_univ_two, Prod.norm_def] using hN 2 le_rfl
  · refine ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans ?_
    simpa [Fin.prod_univ_two, Prod.norm_def] using hN 2 le_rfl

theorem lap_bound (hJ : ContDiff ℝ ∞ J) (hN : Through 2 J x N) :
    ‖negativeLaplacian J x‖ ≤ 2 * N := by
  rw [negativeLaplacian, Prod.norm_def]
  refine max_le (scalar_lap_bound hJ.fst ?_) (scalar_lap_bound hJ.snd ?_)
  · simpa [Function.comp_def] using Through.map (ContinuousLinearMap.fst ℝ ℝ ℝ) hJ hN
  · simpa [Function.comp_def] using Through.map (ContinuousLinearMap.snd ℝ ℝ ℝ) hJ hN

/-- Before projection. The viscosity term uses the negative Laplacian. -/
def residual (ν : ℝ) (w : Plane → Plane) (F v : Plane) (x : Plane) : Plane :=
  F - v - ν • negativeLaplacian w x - transport w w x

def changeField (ν : ℝ) (w J : Plane → Plane) (x : Plane) : Plane :=
  ν • negativeLaplacian J x + transport w J x + transport J w x - transport J J x

theorem change_smooth (hw : ContDiff ℝ ∞ w) (hJ : ContDiff ℝ ∞ J) (ν : ℝ) :
    ContDiff ℝ ∞ (changeField ν w J) :=
  ((((negativeLaplacian_contDiff hJ).const_smul ν).add (transport_contDiff hw hJ)).add
    (transport_contDiff hJ hw)).sub (transport_contDiff hJ hJ)

theorem residual_change (hw : ContDiff ℝ ∞ w) (hJ : ContDiff ℝ ∞ J)
    (ν : ℝ) (F D v x : Plane) :
    residual ν (w - J) F (v - D) x - residual ν w (F + D) v x = changeField ν w J x := by
  have hl : negativeLaplacian (w - J) x = negativeLaplacian w x - negativeLaplacian J x := by
    have hh : negativeLaplacian ((w-J)+J) = negativeLaplacian (w-J) + negativeLaplacian J :=
      negativeLaplacian_add (hw.sub hJ) hJ
    rw [sub_add_cancel] at hh
    exact eq_sub_iff_add_eq.mpr (congrFun hh x).symm
  simp only [residual, changeField, hl, smul_sub, transport,
    fderiv_sub (hw.differentiable (by simp) x) (hJ.differentiable (by simp) x),
    Pi.sub_apply, sub_apply, map_sub]
  abel

theorem change_bound (hJ : ContDiff ℝ ∞ J) (hν : |ν| ≤ V)
    (hW : Through 1 w x W) (hN : Through 2 J x N) :
    ‖changeField ν w J x‖ ≤ 2 * (V + W + N) * N := by
  have hv : ‖ν • negativeLaplacian J x‖ ≤ V * (2 * N) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hν (lap_bound hJ hN) (norm_nonneg _) ((abs_nonneg _).trans hν)
  have h₁ := transport_bound (by decide) hW hN
  have h₂ := transport_bound le_rfl hN hW
  have h₃ := transport_bound (by decide) hN hN
  unfold changeField
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv h₁)) h₂))
    h₃) ?_)
  nlinarith [sq_nonneg N]

end SingleControl.Theorems.Auxiliary
