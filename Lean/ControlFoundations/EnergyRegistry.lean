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
# Periodic energy identities and paired forcing

The spatial measure `haar` is probability Haar measure on the actual torus
R²/(2π Z)². Consequently `ordinaryL2Norm` multiplies its L2 norm by 2π.
Complex component classes are used for Fourier compatibility; `IsReal`
requires the velocity to be real almost everywhere. Every spatial derivative
below is an actual real Fréchet derivative of the periodic planar lift.
-/

@[expose] public section

noncomputable section
namespace ControlFoundations.EnergyRegistry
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
/-- The physical force formed from the same two fixed profiles. -/
def forcing (g : Fin 2 → C(Torus, Plane)) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) : C(Torus, Plane) := ∑ i, c t i • g i
/-- The unprojected Navier–Stokes right-hand side f + νΔv -(v·∇)v -∇p. -/
def rhs (ν : ℝ) (v f : C(Torus, Plane)) (p : C(Torus, ℝ))
    (q : Torus) : Plane :=
  f q - ν • negativeLaplacian (lift v) (representative q) -
    fderiv ℝ (lift v) (representative q) (v q) -
    gradient (scalarLift p) (representative q)
/-- Ordinary-volume integral of the squared physical velocity gradient. -/
def gradientEnergy (v : C(Torus, Plane)) : ℝ :=
  period ^ 2 * ∑ j : Fin 2, ∑ i : Fin 2,
    ∫ q, |component (fderiv ℝ (lift v) (representative q) (direction j)) i| ^ 2 ∂haar
/-- Twice the ordinary-volume instantaneous forcing power. -/
def power (f : C(Torus, Plane)) (u : L2) : ℝ :=
  period ^ 2 * (2 * (inner ℂ (toL2 f) u).re)
/-- Bounded measurable real scalar controls, continuous away from finitely
many switches and individually in L-infinity on the prescribed time interval. -/
def IsAdmissible (T : ℝ) (switches : Finset ℝ) (c : ℝ → Fin 2 → ℝ) : Prop :=
  StronglyMeasurable c ∧ (∃ B : ℝ, 0 ≤ B ∧ ∀ t i, |c t i| ≤ B) ∧
  (∀ t, t ∉ switches → ContinuousAt c t) ∧
  (∀ i, MemLp (fun t => c t i) ⊤ (volume.restrict (Icc 0 T)))

/-- An actual L2 solution with smooth spatial representatives at positive
times, its physical pressure equation off finitely many switches, finite
integrated physical gradient energy, and the exact energy balance. -/
structure ControlledSolution (ν T : ℝ) (g : Fin 2 → C(Torus, Plane))
    (c : ℝ → Fin 2 → ℝ) (u₀ : L2) where
  state : ℝ → L2
  velocity : ℝ → C(Torus, Plane)
  pressure : ℝ → C(Torus, ℝ)
  switches : Finset ℝ
  continuous_state : Continuous state
  initial : state 0 = u₀
  admissible : IsAdmissible T switches c
  smooth_control : ContDiff ℝ (⊤ : ℕ∞) c
  control_support : tsupport c ⊆ Ioo 0 T
  smooth_velocity : ∀ t, 0 < t → IsSmooth (velocity t)
  smooth_pressure : ∀ t, 0 < t → ContDiff ℝ (⊤ : ℕ∞) (scalarLift (pressure t))
  represents_state : ∀ t, 0 < t → toL2 (velocity t) = state t
  divergence_free : ∀ t, 0 < t → ∀ x, divergence (lift (velocity t)) x = 0
  equation : ∀ t ∈ Ioo 0 T, t ∉ switches → ∃ d : L2,
    HasDerivAt state d t ∧ ∀ i, ∀ᵐ q ∂haar,
      d i q = (component (rhs ν (velocity t) (forcing g c t) (pressure t) q) i : ℂ)
  state_memLp_top : MemLp state ⊤ (volume.restrict (Icc 0 T))
  gradient_energy_integrable : IntegrableOn (fun t => gradientEnergy (velocity t)) (Icc 0 T)
  energy_balance : ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T →
    period ^ 2 * ‖state t‖ ^ 2 + 2 * ν * (∫ q in s..t, gradientEnergy (velocity q)) =
      period ^ 2 * ‖state s‖ ^ 2 + ∫ q in s..t, power (forcing g c q) (state q)

/-- Two fixed smooth solenoidal localized profiles approximately control
every pair of real solenoidal L2 states with a common mean by smooth
coefficients compactly supported in the open time interval, at every positive
viscosity and prescribed positive time, in the ordinary-volume L2 norm. -/
def PairControllability (ω : Set Torus) : Prop :=
  ∃ g : Fin 2 → C(Torus, Plane),
    (∀ i, IsSmooth (g i)) ∧ (∀ i, tsupport (g i) ⊆ ω) ∧
    (∀ i, HasCompactSupport (g i)) ∧
    (∀ i x, divergence (lift (g i)) x = 0) ∧
    (∀ i, (∫ q, g i q ∂haar) = 0) ∧
    ∀ ν : ℝ, 0 < ν → ∀ u₀ u₁ : L2,
      IsReal u₀ → IsWeaklySolenoidal u₀ → IsReal u₁ → IsWeaklySolenoidal u₁ →
      mean u₀ = mean u₁ → ∀ T ε : ℝ, 0 < T → 0 < ε →
      ∃ c : ℝ → Fin 2 → ℝ, ∃ w : ControlledSolution ν T g c u₀,
        (∀ t q, q ∉ ω → forcing g c t q = 0) ∧ ordinaryL2Norm (w.state T - u₁) < ε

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

/-- Approximation of an arbitrary Hʳ target from an L² initial velocity.
The pair of physical profiles is fixed before the choice of r and ν. -/
def SobolevStatement (ω : Set Torus) : Prop :=
  ∃ g : Fin 2 → C(Torus, Plane),
    (∀ i, IsSmooth (g i)) ∧ (∀ i, tsupport (g i) ⊆ ω) ∧
    (∀ i, HasCompactSupport (g i)) ∧
    (∀ i x, divergence (lift (g i)) x = 0) ∧
    (∀ i, (∫ q, g i q ∂haar) = 0) ∧
    ∀ ν : ℝ, 0 < ν → ∀ r : ℕ, ∀ u₀ u₁ : L2,
      IsReal u₀ → IsWeaklySolenoidal u₀ → IsReal u₁ → IsWeaklySolenoidal u₁ →
      MemHs r u₁ → mean u₀ = mean u₁ → ∀ T ε : ℝ, 0 < T → 0 < ε →
      ∃ c : ℝ → Fin 2 → ℝ, ∃ w : ControlledSolution ν T g c u₀,
        (∀ t q, q ∉ ω → forcing g c t q = 0) ∧
        MemHs r (w.state T) ∧ MemHs r (w.state T - u₁) ∧ hsNorm r (w.state T - u₁) < ε

end ControlFoundations.EnergyRegistry
