module
public import SingleControl.PeriodicQuantitativeProductPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The manuscript's Galerkin estimate in the physical Sobolev norms -/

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
open FourierGalerkinForms (stokesVector)
variable {S : Finset Frequency} {t : ℝ}
open ControlFoundations.Registry (L2 hsNorm)
open ControlFoundations.PhysicalObservations (physical realization realization_realize)

private theorem scale_energy {r y z x f c a : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c)
    (h : r + ν*y^2 ≤ c*(1+z^2)*x^2 + c*f^2) :
    a^2*r + ν*(a*y)^2 ≤ c*(1+(a*z)^2)*(a*x)^2 + c*(a*f)^2 := by
  have he := one_le_pow₀ ha (n:=2)
  calc
    _ = a^2*(r + ν*y^2) := by ring
    _ ≤ a^2*(c*(1+z^2)*x^2 + c*f^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = c*(1+z^2)*(a*x)^2 + c*(a*f)^2 := by ring
    _ ≤ _ := by
      refine add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hc) (sq_nonneg _)) _
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg z) he

/-- The physical Galerkin inequality. The constants are fixed before the
cutoff, velocity, viscosity and force. Only the force value at the chosen
time needs the one-lower Sobolev order. All finite Fourier cutoffs, including
the zero mode, are included. -/
theorem smooth (m : ℕ) (hm : 2 ≤ m) (hl : 0 < l) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Finset Frequency} {ν t : ℝ}, ν ∈ Icc l L →
      ∀ {u : ℝ → Space S} (f : ℝ → TorusL2) (g : Sobolev ((m-1:ℕ):ℝ)), f t = g.val →
        IsReal g.val → HasDerivAt u (physicalRhs S (ν/period^2) f t (u t)) t →
        ∃ d, HasDerivAt (fun s => hsNorm m (torus S (u s))^2) d t ∧
          d + ν * hsNorm (m+1) (torus S (u t))^2 ≤
            C * (1 + hsNorm 2 (torus S (u t))^2) * hsNorm m (torus S (u t))^2 +
              C * hsNorm (m-1) (realization (m-1) g)^2 := by
  cases m with
  | zero => omega
  | succ j =>
    have hc := growth_nonneg hl hL.le (4 * constant (j+1))
    refine ⟨_,hc,?_⟩
    intro S ν t hν u f g ht hg hu
    obtain ⟨d,hd,he⟩ := high_ode j hm hl hν f g ht hg hu
    refine ⟨(period^2)^2*d,?_,?_⟩
    · simpa only [torus_norm,mul_pow] using hd.const_mul ((period^2)^2)
    · simp only [torus_norm,load_norm]
      exact scale_energy period_ge hc he

end SingleControl.PeriodicQuantitative
