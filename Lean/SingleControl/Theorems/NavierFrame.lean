module
public import Boundary.VectorEquiv
public import Boundary.Stream
public import FlowAnalysis.GlobalVectorCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The velocity gradient in a positively oriented orthonormal frame -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Navier
open LocalizedBoundary.Spatial
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open FlowAnalysis.PhysicalStress (directional)
open scoped InnerProductSpace

/-- Express a coordinate differential in the Euclidean inner product. -/
def gradient (A : Plane →L[ℝ] Plane) : Vec →L[ℝ] Vec :=
  vectorEquiv.toContinuousLinearMap.comp (A.comp vectorEquiv.symm.toContinuousLinearMap)

def strain (A : Plane →L[ℝ] Plane) : Vec →L[ℝ] Vec :=
  (1/2 : ℝ) • (gradient A + ContinuousLinearMap.adjoint (gradient A))

theorem strain_pairing (A : Plane →L[ℝ] Plane) (n τ : Vec) :
    2 * ⟪strain A n,τ⟫_ℝ = ⟪gradient A n,τ⟫_ℝ + ⟪gradient A τ,n⟫_ℝ := by
  rw [strain, smul_apply, real_inner_smul_left, add_apply,
    inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm n]
  ring

private theorem coordinates (A : Plane →L[ℝ] Plane) (v : Vec) :
    gradient A v = vector (v 0 • A (1,0) + v 1 • A (0,1)) := by
  change vector (A (v 0,v 1)) = _
  rw [← map_smul,← map_smul,← map_add]
  simp

private theorem skew_pairing (A : Plane →L[ℝ] Plane) (n : Vec) :
    ⟪gradient A n,turn n⟫_ℝ - ⟪gradient A (turn n),n⟫_ℝ =
      ((A (1,0)).2 - (A (0,1)).1) * ⟪n,n⟫_ℝ := by
  rw [coordinates,coordinates,PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply]
  simp [Fin.sum_univ_two, vector]
  ring

theorem curl_pairing {u : Plane → Plane} {x : Plane} (hu : DifferentiableAt ℝ u x)
    {n : Vec} (hn : ‖n‖ = 1) :
    ⟪gradient (fderiv ℝ u x) n,turn n⟫_ℝ - ⟪gradient (fderiv ℝ u x) (turn n),n⟫_ℝ =
      planarCurl u x := by
  rw [skew_pairing,real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  unfold planarCurl directional
  rw [fderiv.snd hu,fderiv.fst hu]
  rfl

end SingleControl.Theorems.Navier
