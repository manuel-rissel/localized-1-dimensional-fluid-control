module
public import SingleControl.Theorems.FourierInversion

/-! # Oddness is preserved by the Navier–Stokes equation

At the origin the half-turn acts on a velocity by u(x) ↦ −u(−x).
The sign from the derivative cancels the sign of the transformed velocity.
A translation then gives the same covariance at an arbitrary centre.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar Planar.Fourier Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder

namespace HalfTurn
open PhysicalTranslation (translate operator_hasDerivAt operator_realize)
open PhysicalTranslatedControl (transportField rhs_translate)
open PhysicalControlReachability (rhs)
open PhysicalQuadratic (selfConvection)
open ViscousProfiles (viscousSobolev viscousSobolev_eq_smooth)
open TorusLaplacian (negativeLaplacianSmooth_fourier stokesSymbol stokesSymbol_eq)
open TorusSobolev (Sobolev projection)
local notation "P" => ℝ × ℝ

/-- The pushforward of a periodic velocity by the half-turn about p. -/
def turn (p : P) : SmoothField →ₗ[ℝ] SmoothField :=
  (translate (p+p)).comp (-pull)

theorem turn_apply (p : P) (u : SmoothField) (x : P) :
    (turn p u).val x = -u.val (p+p-x) := by
  change -u.val (-(x-(p+p))) = _
  rw [neg_sub]

private theorem derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : P → E) (hg : Differentiable ℝ g) (x d : P) :
    fderiv ℝ (fun y => -g (-y)) x d = fderiv ℝ g (-x) d := by
  let L := -ContinuousLinearMap.id ℝ (ℝ × ℝ)
  change fderiv ℝ (fun y => -(g ∘ L) y) x d = _
  rw [fderiv_fun_neg,fderiv_comp x (hg _) (L.differentiable _),L.fderiv]
  change -(fderiv ℝ g (-x) (-d)) = _
  rw [map_neg,neg_neg]

theorem solenoidal {u : SmoothField} (hu : u ∈ solenoidalFields) :
    -pull u ∈ solenoidalFields := by
  intro x
  let f (p : P) := (u.val p).1
  let g (p : P) := (u.val p).2
  change fderiv ℝ (fun p => -f (-p)) x (1,0) +
    fderiv ℝ (fun p => -g (-p)) x (0,1) = 0
  rw [derivative f ((smooth u).fst.differentiable (by simp)),
    derivative g ((smooth u).snd.differentiable (by simp))]
  exact hu (-x)

theorem transport (u v : SmoothField) :
    transportField (-pull u) (-pull v) = -pull (transportField u v) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => -v.val (-y)) x (-u.val (-x)) =
    -fderiv ℝ v.val (-x) (u.val (-x))
  rw [derivative v.val ((smooth v).differentiable (by simp)),map_neg]

theorem convection (m : ℕ) (u : SmoothField) :
    selfConvection m (-pull u : SmoothField) (smooth _) (periodic _) =
      -reflect m (selfConvection m u (smooth u) (periodic u)) := by
  change projection (m:ℝ) (realize m (transportField (-pull u) (-pull u))) =
    -reflect m (projection (m:ℝ) (realize m (transportField u u)))
  rw [transport,map_neg,map_neg,reflect_projection,reflect_realize]

private theorem symbol (m : ℕ) (u : SmoothField) (j : Frequency) :
    fourier (viscousSobolev m u (smooth u) (periodic u)).val j =
      stokesSymbol j • fourier (realize m u).val j := by
  rw [viscousSobolev_eq_smooth,SmoothSobolev.ofSmoothVector_underlying,
    negativeLaplacianSmooth_fourier]
  rfl

theorem viscous (m : ℕ) (u : SmoothField) :
    viscousSobolev m (-pull u : SmoothField) (smooth _) (periodic _) =
      -reflect m (viscousSobolev m u (smooth u) (periodic u)) := by
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext j
  change fourier _ j = fourier (-(reflect m (viscousSobolev m u (smooth u) (periodic u))).val) j
  rw [symbol,map_neg,map_neg]
  change stokesSymbol j • fourier (-(realize m (pull u)).val) j = -fourier _ j
  rw [map_neg,lp.coeFn_neg,Pi.neg_apply,pull_fourier,reflect_fourier,symbol,
    stokesSymbol_eq,stokesSymbol_eq,TorusReal.squaredFrequency_neg,smul_neg]

theorem rhs_origin (m : ℕ) (ν : ℝ) (u f : SmoothField) :
    rhs m ν (-pull u) (-pull f) = -reflect m (rhs m ν u f) := by
  let A := ((reflect m).toContinuousLinearMap.restrictScalars ℝ)
  change _ = -A (rhs m ν u f)
  rw [rhs,rhs,map_sub,map_sub,map_smul,viscous,convection,map_neg,map_neg]
  change -projection (m:ℝ) (realize m (pull f)) - ν • -reflect m _ - -reflect m _ =
    -(reflect m (projection (m:ℝ) (realize m f)) - ν • reflect m _ - reflect m _)
  rw [reflect_projection,reflect_realize,smul_neg]
  abel

variable {ν T : ℝ} {u F : ℝ → SmoothField}

theorem motion_origin (hu : Motion ν T u F) :
    Motion ν T (fun t => -pull (u t)) (fun t => -pull (F t)) := by
  refine ⟨fun t ht => solenoidal (hu.sol t ht),?_⟩
  intro m t ht
  have h := (((reflect m).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (hu.deriv m t ht)).neg
  rw [rhs_origin]
  simp only [map_neg,Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
    LinearIsometry.coe_toContinuousLinearMap,reflect_realize] at h ⊢
  exact h

theorem motion_turn (hu : Motion ν T u F) (p : P) :
    Motion ν T (fun t => turn p (u t)) (fun t => turn p (F t)) := by
  have h := motion_origin hu
  refine ⟨fun t ht => ForcedGeometry.translated_solenoidal (p+p) (h.sol t ht),?_⟩
  intro m t ht
  have hd := operator_hasDerivAt m (p+p) (h.deriv m t ht)
  simp only [operator_realize,← rhs_translate] at hd
  exact hd

/-- Uniqueness with the actual transformed forcing yields central oddness
at every time, including the terminal time. -/
theorem odd_motion (hu : Motion ν T u F) (hν : 0 ≤ ν) (p : P)
    (h₀ : u 0 = 0) (hF : ∀ t, turn p (F t) = F t) :
    ∀ t ∈ Icc 0 T, turn p (u t) = u t := by
  have ht := motion_turn hu p
  rw [show (fun t => turn p (F t)) = F from funext hF] at ht
  exact ht.unique hu hν (by rw [h₀,map_zero])

end HalfTurn
end SingleControl.Theorems
