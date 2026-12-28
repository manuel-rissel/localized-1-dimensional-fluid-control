module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

/-!
# Periodic velocity spaces, energy solutions and paired forcing

The spatial measure `haar` is probability Haar measure on the actual torus
R²/(2π Z)². Consequently `ordinaryL2Norm` multiplies its L2 norm by 2π.
Complex component classes are used for Fourier compatibility; `IsReal`
requires the velocity to be real almost everywhere. Every spatial derivative
below is an actual real Fréchet derivative of the periodic planar lift.
-/

@[expose] public section

noncomputable section
namespace ControlFoundations.Registry
open Set MeasureTheory
open scoped ENNReal ComplexConjugate

/-- The spatial period of the torus. -/
def period : ℝ := 2 * Real.pi
/-- Positivity of the fixed spatial period. -/
theorem period_pos : 0 < period := by unfold period; positivity
instance : Fact (0 < period) := ⟨period_pos⟩
/-- The product of two actual quotient circles. -/
abbrev Torus := Fin 2 → AddCircle period
/-- Real planar coordinates and velocities. -/
abbrev Plane := ℝ × ℝ
/-- The quotient map from the physical plane. -/
def toTorus (x : Plane) : Torus := ![(x.1 : AddCircle period), (x.2 : AddCircle period)]
/-- An arbitrary representative of a torus point. Derivatives of periodic
lifts take the same values at every representative. -/
def representative (q : Torus) : Plane := ((q 0).out, (q 1).out)
/-- Normalized product Haar measure. -/
def haar : Measure Torus :=
  Measure.pi (fun _ : Fin 2 => @AddCircle.haarAddCircle period ⟨period_pos⟩)
instance haar_isProbability : IsProbabilityMeasure haar := by
  unfold haar
  infer_instance
/-- Actual componentwise L2 equivalence classes, with the Euclidean product norm. -/
abbrev L2 := PiLp 2 (fun _ : Fin 2 => Lp ℂ 2 haar)
/-- The two real components of a planar vector. -/
def component (v : Plane) : Fin 2 → ℝ := ![v.1, v.2]
/-- The two physical coordinate directions. -/
def direction : Fin 2 → Plane := ![(1, 0), (0, 1)]
/-- The periodic planar lift of a quotient vector field. -/
def lift (v : C(Torus, Plane)) : Plane → Plane := fun x => v (toTorus x)
/-- The periodic planar lift of a real quotient scalar field. -/
def scalarLift (p : C(Torus, ℝ)) : Plane → ℝ := fun x => p (toTorus x)
/-- Smoothness of the actual periodic planar lift. -/
def IsSmooth (v : C(Torus, Plane)) : Prop := ContDiff ℝ (⊤ : ℕ∞) (lift v)
/-- The actual physical divergence. -/
def divergence (v : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ (fun y => (v y).1) x (1, 0) + fderiv ℝ (fun y => (v y).2) x (0, 1)
/-- Almost-everywhere reality of both velocity components. -/
def IsReal (u : L2) : Prop := ∀ i, ∀ᵐ q ∂haar, conj (u i q) = u i q
/-- Distributional zero divergence against every smooth periodic scalar test. -/
def IsWeaklySolenoidal (u : L2) : Prop :=
  ∀ φ : C(Torus, ℂ), ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => φ (toTorus x)) →
    (∑ i : Fin 2, ∫ q, conj (fderiv ℝ (fun x : Plane => φ (toTorus x))
      (representative q) (direction i)) * u i q ∂haar) = 0
/-- The actual normalized spatial mean of both L2 components. -/
def mean (u : L2) : Fin 2 → ℂ := fun i => ∫ q, u i q ∂haar
/-- The ordinary spatial-volume L2 norm; the torus has area (2π)². -/
def ordinaryL2Norm (u : L2) : ℝ := period * ‖u‖
/-- A continuous real quotient vector field embedded into its actual L2 classes. -/
def toL2 (v : C(Torus, Plane)) : L2 :=
  WithLp.toLp 2 (fun i =>
    (⟨fun q => (component (v q) i : ℂ), by
      fin_cases i
      · exact Complex.continuous_ofReal.comp v.continuous.fst
      · exact Complex.continuous_ofReal.comp v.continuous.snd⟩ : C(Torus, ℂ)).toLp 2 haar ℂ)
/-- The componentwise physical negative Laplacian -Δ. -/
def negativeLaplacian (v : Plane → Plane) (x : Plane) : Plane :=
  (-(fderiv ℝ (fun y => fderiv ℝ (fun z => (v z).1) y (1, 0)) x (1, 0) +
      fderiv ℝ (fun y => fderiv ℝ (fun z => (v z).1) y (0, 1)) x (0, 1)),
   -(fderiv ℝ (fun y => fderiv ℝ (fun z => (v z).2) y (1, 0)) x (1, 0) +
      fderiv ℝ (fun y => fderiv ℝ (fun z => (v z).2) y (0, 1)) x (0, 1)))
/-- The actual physical pressure gradient. -/
def gradient (p : Plane → ℝ) (x : Plane) : Plane :=
  (fderiv ℝ p x (1, 0), fderiv ℝ p x (0, 1))

/-- Real weakly solenoidal velocities, without a restriction on the mean. -/
def Velocity (u : L2) : Prop := IsReal u ∧ IsWeaklySolenoidal u

/-- The real pairing for probability Haar measure. -/
def pairing (u v : L2) : ℝ := (inner ℂ u v).re

/-! ## Sobolev membership and prescribed forces -/

/-- Fourier coefficient at the integer frequency k in component i. -/
def coeff (u : L2) (k : ℤ × ℤ) (i : Fin 2) : ℂ :=
  ∫ q : Torus, conj (fourier k.1 (q 0) * fourier k.2 (q 1)) * u i q ∂haar

/-- The squared spatial frequency for the torus of period 2π. -/
def waveSq (k : ℤ × ℤ) : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

/-- A summand in the squared inhomogeneous Sobolev norm. -/
def hsTerm (r : ℕ) (u : L2) (k : ℤ × ℤ) : ℝ :=
  (1 + waveSq k) ^ r * ∑ i : Fin 2, ‖coeff u k i‖ ^ 2

/-- Actual summability is required; a nonsummable series is not assigned
Sobolev membership merely because Lean defines its tsum to be zero. -/
def MemHs (r : ℕ) (u : L2) : Prop := Summable (hsTerm r u)

/-- Sobolev norm with the ordinary Lebesgue measure convention. -/
def hsNorm (r : ℕ) (u : L2) : ℝ := period * Real.sqrt (∑' k, hsTerm r u k)

/-- L² in time with values in Hʳ, expressed using actual L² classes and
their Fourier coefficients. Summability is imposed almost everywhere. -/
def MemL2Hs (r : ℕ) (T : ℝ) (f : ℝ → L2) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Icc 0 T)) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), MemHs r (f t)) ∧
  Integrable (fun t => hsNorm r (f t) ^ 2) (volume.restrict (Icc 0 T))

/-- The given force may have nonzero divergence and nonzero average. -/
def PrescribedForce (r : ℕ) (T : ℝ) (f : ℝ → L2) : Prop :=
  MemL2Hs (max 2 r - 1) T f ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)

/-- Dirichlet energy with probability Haar measure, defined by Fourier
coefficients. It is used only together with H¹ membership. -/
def dissipation (u : L2) : ℝ :=
  ∑' k : ℤ × ℤ, waveSq k * ∑ i : Fin 2, ‖coeff u k i‖ ^ 2

/-! ## Physical controls and solutions -/

/-- Two fixed smooth solenoidal profiles, supported in the prescribed
open set, with vanishing spatial averages. -/
def Profiles (ω : Set Torus) (g : Fin 2 → C(Torus, Plane)) : Prop :=
  (∀ i, IsSmooth (g i)) ∧
  (∀ i, tsupport (g i) ⊆ ω) ∧
  (∀ i, HasCompactSupport (g i)) ∧
  (∀ i x, divergence (lift (g i)) x = 0) ∧
  (∀ i, (∫ q, g i q ∂haar) = 0)

/-- Each scalar coefficient is smooth on the real line and has compact
support in the open control time interval. -/
def Admissible (T : ℝ) (c : Fin 2 → ℝ → ℝ) : Prop :=
  ∀ i, ContDiff ℝ (⊤ : ℕ∞) (c i) ∧ HasCompactSupport (c i) ∧
    tsupport (c i) ⊆ Ioo 0 T

/-- The additional physical force uses exactly the specified profile family. -/
def forcing (g : Fin 2 → C(Torus, Plane)) (c : Fin 2 → ℝ → ℝ) (t : ℝ) : L2 :=
  ∑ i, c i t • toL2 (g i)

/-- Total force, including the prescribed, possibly nonsolenoidal part. -/
def totalForce (f : ℝ → L2) (g : Fin 2 → C(Torus, Plane))
    (c : Fin 2 → ℝ → ℝ) (t : ℝ) : L2 := f t + forcing g c t

/-- Pairing of the weak viscous term with a smooth test velocity. -/
def diffusion (u : L2) (φ : C(Torus, Plane)) : ℝ :=
  ∑ i : Fin 2, ∫ q, (u i q).re *
    component (negativeLaplacian (lift φ) (representative q)) i ∂haar

/-- The nonlinear term after periodic integration by parts. -/
def transport (u : L2) (φ : C(Torus, Plane)) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∫ q, (u i q).re * (u j q).re *
    component (fderiv ℝ (lift φ) (representative q) (direction j)) i ∂haar

/-- Right hand side of the scalar momentum equation tested against φ. -/
def testedRHS (ν : ℝ) (u h : L2) (φ : C(Torus, Plane)) : ℝ :=
  pairing h (toL2 φ) - ν * diffusion u φ + transport u φ

/-- Integrated momentum equation against every smooth solenoidal
periodic velocity, including constant tests. -/
def Momentum (ν T : ℝ) (u h : ℝ → L2) : Prop :=
  ∀ φ : C(Torus, Plane), IsSmooth φ → (∀ x, divergence (lift φ) x = 0) →
    IntegrableOn (fun s => testedRHS ν (u s) (h s) φ) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, pairing (u t) (toL2 φ) = pairing (u 0) (toL2 φ) +
      ∫ s in (0 : ℝ)..t, testedRHS ν (u s) (h s) φ

/-- An energy solution with the stated initial trace, weak momentum
equation and energy balance. Spatial derivatives fall only on smooth tests. -/
structure Solution (ν T : ℝ) (u₀ : L2) (h u : ℝ → L2) : Prop where
  initial : u 0 = u₀
  continuous : ContinuousOn u (Icc 0 T)
  solenoidal : ∀ t ∈ Icc 0 T, Velocity (u t)
  energy_class : MemL2Hs 1 T u
  momentum : Momentum ν T u h
  dissipation_integrable : IntegrableOn (fun t => dissipation (u t)) (Icc 0 T)
  power_integrable : IntegrableOn (fun t => pairing (h t) (u t)) (Icc 0 T)
  balance : ∀ t ∈ Icc 0 T,
    ‖u t‖ ^ 2 + 2 * ν * (∫ s in (0 : ℝ)..t, dissipation (u s)) =
      ‖u₀‖ ^ 2 + 2 * (∫ s in (0 : ℝ)..t, pairing (h s) (u s))

/-- Equality of the real L² orthogonal projections onto E, written without
a choice of orthonormal basis. -/
def SameProjection (E : Submodule ℝ L2) (u v : L2) : Prop :=
  ∀ e ∈ E, pairing u e = pairing v e

/-- Sobolev approximation and exact finite-dimensional observation of the
same terminal velocity. The membership assertions guard the series norm. -/
def Terminal (r : ℕ) (ε : ℝ) (E : Submodule ℝ L2) (u target : L2) : Prop :=
  MemHs r u ∧ MemHs r (u - target) ∧ hsNorm r (u - target) < ε ∧
    SameProjection E u target

/-- Two fixed spatial profiles are chosen before viscosity, time,
regularity order, prescribed force, initial and terminal data, accuracy,
and the observed finite-dimensional subspace. -/
def PairControllability (ω : Set Torus) : Prop :=
  ∃ g : Fin 2 → C(Torus, Plane), Profiles ω g ∧
    ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ f : ℝ → L2, PrescribedForce r T f →
    ∀ u₀ target : L2, Velocity u₀ → Velocity target → MemHs r target →
    mean target = mean u₀ + (∫ t in (0 : ℝ)..T, mean (f t)) →
    ∀ ε : ℝ, 0 < ε →
    ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E → (∀ e ∈ E, Velocity e) →
    ∃ c : Fin 2 → ℝ → ℝ, Admissible T c ∧
      ∃ u : ℝ → L2, Solution ν T u₀ (totalForce f g c) u ∧
        Terminal r ε E (u T) target

end ControlFoundations.Registry
