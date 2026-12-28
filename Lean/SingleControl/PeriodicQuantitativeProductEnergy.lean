module
public import SingleControl.PeriodicQuantitativeProduct
public import FlowAnalysis.FourierGalerkinHighEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The exact Fourier-weight dissipation at every order -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

open TorusSobolev TorusFourier FourierLeray FourierSobolevEnergy
open TorusSmooth SmoothSobolev SobolevLens PhysicalStress CoreTransportSobolev
open SobolevScale SobolevProduct SobolevProductSplits SobolevProductEstimates
open PhysicalHighEnergy SharpNonlinearEnergy
open BoundedDerivative SobolevDerivativeBounds
open ControlFoundations.ForcedHighCauchy

open TorusLaplacian PhysicalEnergy PhysicalEnergyEvolution ViscousProfiles
open PhysicalControlReachability (rhs)
open PhysicalDriftLipschitz (stokes)
open PhysicalTranslatedControl (transportField)
open FourierGalerkinSpace FourierGalerkinEvolution FourierGalerkinDerivatives
open FourierGalerkinProjection RealSobolevDensity TorusReal
open ControlFoundations.Registry (period period_pos)
open FourierGalerkinSpace (field Space)

private theorem scale {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] (r : ℝ) (x : X) : r • x = (r:ℂ) • x :=
  RCLike.real_smul_eq_coe_smul (K:=ℂ) r x

/-- The Fourier embedding defining the Sobolev norm as a real linear map. -/
def embedding (j : ℕ) : Sobolev (j : ℝ) →L[ℝ] FourierL2 :=
  ((weighted (j:ℝ)).mkContinuous 1 (fun u => by rw [one_mul]; exact le_rfl)).restrictScalars ℝ

theorem embed_apply (j : ℕ) (u : Sobolev (j:ℝ)) (k : Frequency) :
    embedding j u k = (sobolevWeight (j:ℝ) k:ℂ) • TorusFourier.fourier u.val k := rfl

theorem embed_norm (j : ℕ) (u : Sobolev (j:ℝ)) : ‖embedding j u‖ = ‖u‖ := rfl

theorem shift (j : ℕ) (u v : Sobolev ((j+1:ℕ):ℝ))
    (a : Sobolev (j:ℝ)) (b : Sobolev ((j+2:ℕ):ℝ)) (ha : u.val = a.val) (hb : v.val = b.val) :
    inner ℂ (embedding (j+1) u) (embedding (j+1) v) =
      inner ℂ (embedding j a) (embedding (j+2) b) := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  simp only [embed_apply,ha,hb,inner_smul_left,inner_smul_right,Nat.cast_succ,
    sobolevWeight_add,Complex.ofReal_mul, map_mul,Complex.conj_ofReal]
  ring

theorem laplace (j : ℕ) (u : SmoothField) :
    embedding j (stokes j u) = period^2 •
      (embedding (j+2) (realize (j+2) u) - embedding j (realize j u)) := by
  change embedding j (viscousSobolev j u (smooth u) (periodic u)) = _
  rw [viscousSobolev_eq_smooth]
  apply lp.ext
  funext k
  simp only [embed_apply,ofSmoothVector_underlying,negativeLaplacianSmooth_fourier,
    stokesSymbol_eq,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,Pi.sub_apply,realize_underlying,
    Nat.cast_add,Nat.cast_ofNat,sobolevWeight_add,SobolevScale.sobolevWeight_two]
  rw [scale (period ^ 2), ← sub_smul, smul_smul, smul_smul]
  congr 1
  unfold period
  push_cast
  ring

theorem viscous (j : ℕ) (u : SmoothField) :
    (inner ℂ (embedding j (stokes j u)) (embedding j (realize j u))).re =
      period^2 * (‖realize (j+1) u‖^2 - ‖realize j u‖^2) := by
  have h := shift j (realize (j+1) u) (realize (j+1) u) (realize j u) (realize (j+2) u)
    (by rw [realize_underlying,realize_underlying])
    (by rw [realize_underlying,realize_underlying])
  rw [laplace,scale (period ^ 2),inner_smul_left,Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero,inner_sub_left,Complex.sub_re,complex_inner_self_re,
    ← inner_conj_symm, Complex.conj_re, ← h, complex_inner_self_re,embed_norm,embed_norm]

end SingleControl.PeriodicQuantitative
