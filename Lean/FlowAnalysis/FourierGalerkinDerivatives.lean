module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinProjection
public import FlowAnalysis.FourierGalerkinEvolution
public import FlowAnalysis.PhysicalHighBootstrap
public import FlowAnalysis.PhysicalPressureRecovery

@[expose] public section

/-!
# Physical derivative energies commute with Fourier Galerkin projection

The actual finite L2 projection is a Fourier cutoff composed with Leray on
real inputs. Every genuine spatial derivative commutes with this projection,
and its test derivative remains in the finite space. Consequently the finite
trajectory has exactly the full physical Navier--Stokes derivative-energy
pairing. No cutoff-dependent error is introduced into the high-energy bounds.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinDerivatives

open Set FourierLeray TorusFourier TorusSobolev TorusReal TorusSmooth TorusDerivatives
open RealSmoothSobolev RealSobolevDensity FourierGalerkinSpace FourierGalerkinForms
open FourierGalerkinProjection FourierGalerkinEvolution
open PhysicalDriftLipschitz PhysicalTranslatedControl PhysicalSobolevLowering
open PhysicalStress Periodization CoreTransportSobolev SmoothSobolev SobolevLens
open DerivativeEnergyCancellation PeriodicSobolev HigherEnergyEvolution BoundedDerivative

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

theorem project_leray (S : Finset Frequency) (u : TorusL2) :
    project S (leray u) = project S u := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_project, inner_project, real_inner_eq_complex_re, real_inner_eq_complex_re,
    leray_self_adjoint, leray_fixed]

theorem project_fourier_real (S : Finset Frequency) (u : TorusL2) (hr : IsReal u)
    (k : Frequency) :
    fourier (project S u).val k =
      if k ∈ symmetricSet S then multiplier k (fourier u k) else 0 := by
  classical
  rw [← project_leray S u, project_underlying S (leray u)
    (leray_preserves_real hr) (leray_idempotent u), truncateL2_fourier, leray_coefficient]

def wordField (u : SmoothField) (js : List (Fin 2)) : SmoothField :=
  ⟨planarWord u js, planarWord_contDiff u (smooth u) js,
    planarWord_periodic u (periodic u) js⟩

theorem wordField_underlying (u : SmoothField) (js : List (Fin 2)) :
    (realize 0 (wordField u js)).val =
      vectorL2 (vectorDerivativeWord (ofPeriodicPlanar u (smooth u) (periodic u)) js) := by
  rw [realize_underlying, ofPeriodicPlanar_planarWord]
  rfl

theorem wordField_fourier (u : SmoothField) (js : List (Fin 2)) (k : Frequency) :
    fourier (realize 0 (wordField u js)).val k =
      (js.map (symbol k)).prod • fourier (realize 0 u).val k := by
  rw [wordField_underlying, vectorWord_fourier]
  rfl

theorem wordField_mem (S : Finset Frequency) (u : Space S) (js : List (Fin 2)) :
    (realize 0 (wordField (field S u) js)).val ∈ subspace S := by
  refine ⟨RealSobolevReality.realize_isReal 0 _, ?_, ?_⟩
  · exact congrArg Subtype.val (PhysicalPhaseSpace.projection_realize 0
      (wordField (field S u) js)
      (planarWord_divergence (field S u) (smooth _) (periodic _) (field_divergence S u) js))
  · intro k hk
    rw [wordField_fourier, field_underlying, coefficient_zero S u k hk, smul_zero]

def wordState (S : Finset Frequency) (js : List (Fin 2)) (u : Space S) : Space S :=
  ⟨(realize 0 (wordField (field S u) js)).val, wordField_mem S u js⟩

theorem wordState_fourier (S : Finset Frequency) (js : List (Fin 2)) (u : Space S)
    (k : Frequency) :
    fourier (wordState S js u).val k = (js.map (symbol k)).prod • fourier u.val k := by
  change fourier (realize 0 (wordField (field S u) js)).val k = _
  rw [wordField_fourier, field_underlying]

/-- Actual spatial differentiation commutes with the finite L2 projection. -/
theorem project_wordField (S : Finset Frequency) (f : SmoothField) (js : List (Fin 2)) :
    project S (realize 0 (wordField f js)).val =
      wordState S js (project S (realize 0 f).val) := by
  classical
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext k
  rw [project_fourier_real S _ (RealSobolevReality.realize_isReal 0 _) k,
    wordState_fourier, project_fourier_real S _ (RealSobolevReality.realize_isReal 0 _) k,
    wordField_fourier]
  by_cases hk : k ∈ symmetricSet S
  · rw [ite_eq_left hk, ite_eq_left hk, map_smul]
  · rw [ite_eq_right hk, ite_eq_right hk, smul_zero]

/-- Self-adjointness removes the actual Galerkin projection from every
physical derivative-energy pairing. -/
theorem word_project_pairing (S : Finset Frequency) (u : Space S) (f : SmoothField)
    (js : List (Fin 2)) :
    (inner ℂ
      (vectorL2 (vectorDerivativeWord
        (ofPeriodicPlanar (field S (project S (realize 0 f).val)) (smooth _) (periodic _)) js))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (field S u) (smooth _) (periodic _)) js))).re =
    (inner ℂ (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar f (smooth f) (periodic f)) js))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (field S u) (smooth _) (periodic _)) js))).re := by
  rw [← wordField_underlying, ← wordField_underlying, ← wordField_underlying,
    ← real_inner_eq_complex_re, ← real_inner_eq_complex_re]
  change inner ℝ (wordState S js (project S (realize 0 f).val)).val (wordState S js u).val = _
  rw [← project_wordField]
  exact inner_project S _ (wordState S js u)

/-- One actual physical representative of the full projected smooth RHS. -/
def rhsField (ν : ℝ) (u f : SmoothField) : SmoothField :=
  PhysicalPressureRecovery.projectedField f - ν • laplacianField u -
    PhysicalPressureRecovery.projectedField (transportField u u)

theorem realize_rhsField (m : ℕ) (ν : ℝ) (u f : SmoothField) :
    realize m (rhsField ν u f) = PhysicalControlReachability.rhs m ν u f := by
  simp only [rhsField, map_sub, map_smul, PhysicalPressureRecovery.realize_projectedField]
  rfl

theorem physicalRhs_eq_project_rhsField (S : Finset Frequency) (ν : ℝ)
    (f : SmoothField) (u : Space S) (t : ℝ) :
    physicalRhs S ν (fun _ => (realize 0 f).val) t u =
      project S (realize 0 (rhsField ν (field S u) f)).val := by
  rw [realize_rhsField]
  change project S ((realize 0 f).val - ν • (stokes 0 (field S u)).val -
    (PhysicalDriftLipschitz.convection 0 (field S u) (field S u)).val) =
      project S (leray (realize 0 f).val - ν • (stokes 0 (field S u)).val -
        (PhysicalDriftLipschitz.convection 0 (field S u) (field S u)).val)
  simp only [map_sub, map_smul, project_leray]

/-- The finite Galerkin RHS has exactly the full physical derivative-energy
rate at every integer order; all constants in the physical bootstrap apply. -/
theorem energy_pairing_eq (S : Finset Frequency) (m : ℕ) (ν : ℝ)
    (u : Space S) (f : SmoothField) (t : ℝ) :
    (2 * ∑ a : MultiIndex m,
      (inner ℂ
        (derivativeField m (ofPeriodicPlanar
          (field S (physicalRhs S ν (fun _ => (realize 0 f).val) t u)) (smooth _) (periodic _)) a)
        (derivativeField m (ofPeriodicPlanar (field S u) (smooth _) (periodic _)) a)).re) =
      PhysicalHighBootstrap.energyRate m ν (field S u) f := by
  rw [physicalRhs_eq_project_rhsField]
  unfold PhysicalHighBootstrap.energyRate
  apply congrArg (fun q : ℝ => 2 * q)
  apply Finset.sum_congr rfl
  intro a _
  rw [← realize_rhsField m ν (field S u) f]
  simp only [realize_apply, multiDerivative_planarSobolev]
  exact word_project_pairing S u (rhsField ν (field S u) f) (coordinateIndices m a)

/-- The actual finite-dimensional ODE yields the high energy derivative
with no differentiated-equation or energy-inequality hypothesis. -/
theorem energy_hasDerivAt (S : Finset Frequency) (m : ℕ) (ν : ℝ)
    {u : ℝ → Space S} (f : SmoothField) {t : ℝ}
    (hu : HasDerivAt u (physicalRhs S ν (fun _ => (realize 0 f).val) t (u t)) t) :
    HasDerivAt (fun s => PhysicalHighBootstrap.energy m (field S (u s)))
      (PhysicalHighBootstrap.energyRate m ν (field S (u t)) f) t := by
  have hr := (realizeMap S m).hasFDerivAt.comp_hasDerivAt t hu
  have hd := derivativeEnergy_hasDerivAt m
    (fun s => ofPeriodicPlanar (field S (u s)) (smooth _) (periodic _))
    (fun a => derivativeField m (ofPeriodicPlanar
      (field S (physicalRhs S ν (fun _ => (realize 0 f).val) t (u t))) (smooth _) (periodic _)) a) t
    (fun a => by
      have h := hasDerivAt_derivativeField_of_planarSobolev m a
        (fun s => (field S (u s) : Plane → Plane)) (fun s => smooth _) (fun s => periodic _) hr
      simpa only [realizeMap_apply, realize_apply, multiDerivative_planarSobolev] using h)
  rw [energy_pairing_eq] at hd
  exact hd

end FlowAnalysis.FourierGalerkinDerivatives
