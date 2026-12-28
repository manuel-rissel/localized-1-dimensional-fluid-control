module
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases

/-!
# A single scalar control for planar Navier–Stokes flows

In a bounded domain we specify the velocity and curl by weak derivatives and the
two traces by Green identities. The same velocity satisfies momentum with a
distributional pressure. The control may be confined to any final window (b,T).
The exact observations and the norm estimate concern the same terminal field. Scalar and vector fields are L² equivalence classes.
The space called H in the paper is Solenoidal Ω. The first entry of a jet
is its value. Its other entries are its two weak partial derivatives.
The inlet density f is denoted by p.u and the outlet density g by p.v.
-/

@[expose] public noncomputable section
namespace PlanarControl.Bounded
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace Real Distributions

/-- Cartesian coordinates for points, with Lebesgue area on the product. -/
abbrev Plane := ℝ × ℝ
/-- Two velocity components with their Euclidean norm. -/
abbrev Vec := EuclideanSpace ℝ (Fin 2)
/-- Ambient square-integrable vector fields. -/
abbrev L2 (Ω : Set Plane) := Lp Vec 2 (volume.restrict Ω)
/-- A field and its two partial derivatives, with the product Hilbert norm. -/
abbrev Jet (Ω : Set Plane) := PiLp 2 (fun _ : Fin 3 => L2 Ω)

/-- The coordinate vector in the source plane. -/
def axis (i : Fin 2) : Plane := if i = 0 then (1, 0) else (0, 1)

/-- The gradient in the two Cartesian coordinates. -/
def gradient (φ : Plane → ℝ) (x : Plane) : Vec :=
  fderiv ℝ φ x (1, 0) • EuclideanSpace.single 0 (1 : ℝ) +
  fderiv ℝ φ x (0, 1) • EuclideanSpace.single 1 (1 : ℝ)

/-- Restrict a continuous, compactly supported test to the domain. -/
def ofTest (Ω : Set Plane) (φ : Plane → Vec) (h : Continuous φ) (k : HasCompactSupport φ) :
    L2 Ω :=
  (h.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Ω) k).toLp φ

/-- The two Cartesian partial derivatives of a smooth test are continuous. -/
theorem continuous_gradient {φ : Plane → ℝ} (h : ContDiff ℝ ∞ φ) :
    Continuous (gradient φ) :=
  (((h.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const).add
    (((h.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const)

/-- A compactly supported test has compactly supported gradient. -/
theorem compact_gradient {φ : Plane → ℝ} (k : HasCompactSupport φ) :
    HasCompactSupport (gradient φ) :=
  ((k.fderiv_apply ℝ (1, 0)).smul_right
    (f' := fun _ => (EuclideanSpace.single 0 (1 : ℝ) : Vec))).add
    ((k.fderiv_apply ℝ (0, 1)).smul_right
      (f' := fun _ => (EuclideanSpace.single 1 (1 : ℝ) : Vec)))

/-- Restrict the gradient of a smooth scalar test to the domain as an L² field. -/
def gradTest (Ω : Set Plane) (φ : Plane → ℝ) (h : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) : L2 Ω :=
  ofTest Ω (gradient φ) (continuous_gradient h) (compact_gradient k)

/-- Restrict the i-th derivative of a smooth vector test to the domain. -/
def dirTest (Ω : Set Plane) (φ : Plane → Vec) (h : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) (i : Fin 2) : L2 Ω :=
  ofTest Ω (fun x => fderiv ℝ φ x (axis i))
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const)
    (k.fderiv_apply ℝ (axis i))

/-- Divergence free, with zero weak normal trace. -/
def Solenoidal (Ω : Set Plane) : Submodule ℝ (L2 Ω) where
  carrier := {u | ∀ (φ : Plane → ℝ) (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ),
    ⟪gradTest Ω φ h k, u⟫_ℝ = 0}
  zero_mem' := by intro φ h k; simp
  add_mem' := by
    intro u v hu hv φ h k
    rw [inner_add_right, hu φ h k, hv φ h k, add_zero]
  smul_mem' := by
    intro c u hu φ h k
    rw [inner_smul_right, hu φ h k, mul_zero]

/-- Graph of the two distributional derivatives, with the product L² norm. -/
def H1 (Ω : Set Plane) : Submodule ℝ (Jet Ω) where
  carrier := {u | ∀ (φ : Plane → Vec) (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ),
    tsupport φ ⊆ Ω → ∀ i : Fin 2,
    ⟪ofTest Ω φ h.continuous k, u i.succ⟫_ℝ + ⟪dirTest Ω φ h k i, u 0⟫_ℝ = 0}
  zero_mem' := by intro φ h k hs i; simp
  add_mem' := by
    intro u v hu hv φ h k hs i
    rw [PiLp.add_apply, PiLp.add_apply, inner_add_right, inner_add_right, add_add_add_comm,
      hu φ h k hs i, hv φ h k hs i, add_zero]
  smul_mem' := by
    intro c u hu φ h k hs i
    rw [PiLp.smul_apply, PiLp.smul_apply, inner_smul_right, inner_smul_right, ← mul_add,
      hu φ h k hs i, mul_zero]

/-- Project a jet to its value (index 0) or a first derivative (indices 1 and 2). -/
def coord (Ω : Set Plane) (i : Fin 3) : Jet Ω →L[ℝ] L2 Ω :=
  PiLp.proj 2 (fun _ : Fin 3 => L2 Ω) i

/-- The H¹ space of solenoidal, tangent velocities. -/
def V (Ω : Set Plane) : Submodule ℝ (Jet Ω) :=
  H1 Ω ⊓ (Solenoidal Ω).comap (coord Ω 0).toLinearMap

/-- Square-integrable real functions on the spatial domain. -/
abbrev Scalar (Ω : Set Plane) := Lp ℝ 2 (volume.restrict Ω)

/-- Smoothness is the existence at every boundary point of a smooth
defining function with nonvanishing gradient. No control arc is prescribed. -/
structure SmoothDomain (Ω : Set Plane) : Prop where
  isOpen : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  nonempty : Ω.Nonempty
  simplyConnected : SimplyConnectedSpace Ω
  smooth : ∀ z ∈ frontier Ω, ∃ ρ : Plane → ℝ,
    ContDiff ℝ ∞ ρ ∧ ρ z = 0 ∧ gradient ρ z ≠ 0 ∧ ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0

/-- A nonempty relatively open portion of the wall. -/
def Accessible (Ω Γ : Set Plane) : Prop :=
  (∃ U : Set Plane, IsOpen U ∧ Γ = U ∩ frontier Ω) ∧ Γ.Nonempty

/-- Product coordinates as Euclidean vectors. -/
def vector (v : Plane) : Vec :=
  v.1 • EuclideanSpace.single 0 (1 : ℝ) + v.2 • EuclideanSpace.single 1 (1 : ℝ)

/-- Counterclockwise rotation through a right angle. -/
def turn : Vec →L[ℝ] Vec :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Vec →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 1 (1 : ℝ)) -
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Vec →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 0 (1 : ℝ))

/-- Disjoint wall arcs parametrized by positively oriented arclength. -/
structure Arcs (Ω Γ : Set Plane) where
  L : ℝ
  d : ℝ
  e : ℝ
  pos : 0 < L
  gap : L < d
  length_pos : d < e
  ξ : ℝ → Plane
  n : ℝ → Vec
  smooth : ContDiff ℝ ∞ ξ
  regular : ContDiff ℝ ∞ n
  inj : InjOn ξ (Icc 0 L ∪ Icc d e)
  wall : MapsTo ξ (Icc 0 L ∪ Icc d e) Γ
  oriented : ∀ y ∈ Icc 0 L ∪ Icc d e, vector (deriv ξ y) = turn (n y)
  normal : ∀ y ∈ Icc 0 L ∪ Icc d e, ∃ ρ : Plane → ℝ,
    ContDiff ℝ ∞ ρ ∧ ρ (ξ y) = 0 ∧ gradient ρ (ξ y) ≠ 0 ∧
    (∀ᶠ x in 𝓝 (ξ y), x ∈ Ω ↔ ρ x < 0) ∧
    n y = ‖gradient ρ (ξ y)‖⁻¹ • gradient ρ (ξ y)

variable {Ω Γ : Set Plane} (c : Arcs Ω Γ)

/-- The two open arclength intervals, with endpoints omitted. -/
def region := Ioo 0 c.L ∪ Ioo c.d c.e

/-- Both densities are extended by zero in the arclength variable. -/
structure Densities where
  u : ℝ → ℝ
  v : ℝ → ℝ
  smooth_u : ContDiff ℝ ∞ u
  smooth_v : ContDiff ℝ ∞ v
  in_pos : ∀ y ∈ Ioo 0 c.L, 0 < u y
  in_off : ∀ y ∉ Ioo 0 c.L, u y = 0
  out_pos : ∀ y ∈ Ioo c.d c.e, 0 < v y
  out_off : ∀ y ∉ Ioo c.d c.e, v y = 0
  mass_u : (∫ y, u y) = 1
  mass_v : (∫ y, v y) = 1

variable {c : Arcs Ω Γ}

/-- Squared Euclidean length in product coordinates. -/
def sq (x : Plane) : ℝ := x.1^2 + x.2^2

/-- A disk large enough to contain the closed support of all three vortices. -/
def disk (z : Plane) (a : ℝ) : Set Plane := {x | sq (x-z) ≤ (3*a)^2}

/-- Section 2.1's glued exponential, radial cutoff and small bump. -/
def Λ (s : ℝ) := if 0 < s then Real.exp (-1 / s) else 0
/-- Smooth radial cutoff equal to one up to b and zero from B onwards, for b < B. -/
def χ (b B s : ℝ) := Λ (B-s) / (Λ (B-s) + Λ (s-b))
/-- Radial bump of positive radius r, supported on the closed radius interval. -/
def bump (r s : ℝ) := Λ (1-s^2/r^2)
/-- Rotate a vector counterclockwise through π/2 in product coordinates. -/
def J (x : Plane) : Plane := (-x.2,x.1)
/-- Vortex about z with angular speed h evaluated at the distance from z. -/
def Z (z : Plane) (h : ℝ → ℝ) (x : Plane) : Plane :=
  h (Real.sqrt (sq (x-z))) • J (x-z)

/-- Three vortices centred at the vertices of an equilateral triangle of side a. -/
def formula (a : ℝ) (z x : Plane) : Vec :=
  vector (Z z (χ (2*a) (5*a/2)) x +
    (Z (z + (a,0)) (χ (a/20) (a/10)) x +
      Z (z + (a*Real.cos (π/3),a*Real.sin (π/3))) (bump (a/1000)) x))

/-- Divergence computed in Cartesian coordinates. -/
def divergence (φ : Plane → Vec) (x : Plane) : ℝ :=
  ∑ i : Fin 2, (fderiv ℝ φ x (axis i)) i

/-- Integrand for the momentum equation after integration by parts in time
and space. Both occurrences of the velocity use the same field. -/
def residual (ν : ℝ) (U : L2 Ω) (u : H1 Ω) (F : L2 Ω)
    (φ : Plane → Vec) (χ : ℝ → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  -deriv χ t * ⟪U x, φ x⟫_ℝ + χ t *
    ((∑ i : Fin 2, (ν * ⟪u.val i.succ x, fderiv ℝ φ x (axis i)⟫_ℝ -
      U x i * ⟪U x, fderiv ℝ φ x (axis i)⟫_ℝ)) - ⟪F x, φ x⟫_ℝ)

/-- The distributional Navier–Stokes equation against separated tests.
We include integrability explicitly so a divergent integral cannot certify
the weak equation by Lean's default integral value. -/
def Momentum (ν b : ℝ) (U : ℝ → L2 Ω) (u : ℝ → H1 Ω) (F : ℝ → L2 Ω) : Prop :=
  ∀ φ : Plane → Vec, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ x, divergence φ x = 0) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo 0 b →
    let R := fun t => residual ν (U t) (u t) (F t) φ χ t
    (∀ᵐ t ∂volume.restrict (Ioo 0 b), IntegrableOn (R t) Ω) ∧
    IntegrableOn (fun t => ∫ x in Ω, R t x) (Ioo 0 b) ∧
    (∫ t in Ioo 0 b, ∫ x in Ω, R t x) = 0

/-- The fixed L² profile realizes the cut-off forcing at every amplitude. -/
def Profile (ω₀ : Set Plane) (a : ℝ) (z : Plane) (W : L2 Ω) : Prop :=
  ContDiff ℝ ∞ (formula a z) ∧ HasCompactSupport (formula a z) ∧ tsupport (formula a z) ⊆ ω₀ ∧
  (∀ x, divergence (formula a z) x = 0) ∧ formula a z (z + (a,0)) ≠ 0 ∧
  ∀ r : ℝ, ⇑(r • W) =ᵐ[volume.restrict Ω] ω₀.indicator (r • formula a z)

/-- Pairings of the normal and curl traces with scalar spatial tests. -/
structure Signals where
  normal : ℝ → (Plane → ℝ) → ℝ
  curl : ℝ → Fin 2 → (Plane → ℝ) → ℝ

/-- Zero normal velocity and zero boundary vorticity. -/
def closedWall : Signals := ⟨0,0⟩

/-- Flux α(g−f) and curl αφ, with both zero on the rest of the wall. -/
def wall (p : Densities c) (φ α : ℝ → ℝ) : Signals where
  normal t ψ := ∫ y in region c, ψ (c.ξ y) * (α t * (p.v y - p.u y))
  curl t i ψ := ∫ y in region c, ψ (c.ξ y) * c.n y i * (α t * φ y)

/-- An energy solution. The Green identities impose the divergence,
normal trace, weak curl derivatives and curl trace using ambient tests. -/
structure Flow (ν T : ℝ) (F : ℝ → L2 Ω) (s : Signals) where
  U : ℝ → L2 Ω
  u : ℝ → H1 Ω
  vort : ℝ → Scalar Ω
  Dvort : Fin 2 → ℝ → Scalar Ω
  continuous : ContinuousOn U (Icc 0 T)
  energy : MemLp u 2 (volume.restrict (Ioo 0 T))
  value : ∀ t ∈ Ioc 0 T, (u t).val 0 = U t
  curl : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂volume.restrict Ω,
    vort t x = (u t).val 1 x 1 - (u t).val 2 x 0
  curl_continuous : ContinuousOn vort (Ioc 0 T)
  curl_energy : ∀ a : ℝ, 0 < a → ∀ i, MemLp (Dvort i) 2 (volume.restrict (Ioo a T))
  momentum : Momentum ν T U u F
  normal : ∀ t ∈ Icc 0 T, ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in Ω, ⟪gradient ψ x, U t x⟫_ℝ) = s.normal t ψ
  vorticity : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ (i : Fin 2) (ψ : Plane → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in Ω, vort t x * fderiv ℝ ψ x (axis i) + Dvort i t x * ψ x) = s.curl t i ψ

/-- Reconstruct the two-component curl gradient from its scalar fields. -/
def gradCurl (D : Fin 2 → Scalar Ω) : L2 Ω :=
  let E := fun i : Fin 2 =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).compLpL
      2 (volume.restrict Ω)
  E 0 (D 0) + E 1 (D 1)

/-- The open time interval on which the pressure acts as a distribution. -/
abbrev timeDomain (T : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo (0:ℝ) T,isOpen_Ioo⟩

/-- Full momentum on arbitrary interior vector tests. Pressure is a distribution
in time with values in mean-zero spatial L². The viscous term uses Δu = J∇curl u. -/
def WithPressure {ν T : ℝ} {F : ℝ → L2 Ω} {s : Signals} (u : Flow ν T F s) : Prop :=
  ∃ p : 𝓓(timeDomain T, ℝ) →L[ℝ] Scalar Ω, ∀ χ, (∫ x in Ω, p χ x) = 0 ∧
    ∀ φ : Plane → Vec, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∃ (w : L2 Ω) (d : Scalar Ω), (⇑w =ᵐ[volume.restrict Ω] φ) ∧
      (⇑d =ᵐ[volume.restrict Ω] divergence φ) ∧
    let r := fun t =>
      let G := gradCurl (fun i => u.Dvort i t)
      let JG := turn.compLpL 2 (volume.restrict Ω) G
      let stress := ∑ i : Fin 2, ∫ x in Ω, u.U t x i * ⟪u.U t x, fderiv ℝ φ x (axis i)⟫_ℝ
      deriv χ t * ⟪w,u.U t⟫_ℝ + χ t * (⟪w,F t⟫_ℝ + ν * ⟪w,JG⟫_ℝ + stress)
    Integrable r (volume.restrict (Ioo 0 T)) ∧ ⟪d,p χ⟫_ℝ + (∫ t in Ioo 0 T, r t) = 0

/-- Square-integrable forcing on the cylinder, represented by its L² slices. -/
def Slices (T : ℝ) (B : ℝ × Plane → Vec) (F : ℝ → L2 Ω) : Prop :=
  MemLp F 2 (volume.restrict (Ioo 0 T)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), ⇑(F t) =ᵐ[volume.restrict Ω] fun x => B (t,x)) ∧
  eLpNorm F 2 (volume.restrict (Ioo 0 T)) = eLpNorm B 2 (volume.restrict (Ioo 0 T ×ˢ Ω))

/-- Smooth coefficient with compact support in the prescribed final window. -/
def Pulse (b T : ℝ) (α : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T

/-- Zero total displacement and a uniform bound on the primitive. -/
def Small (T ζ : ℝ) (α : ℝ → ℝ) : Prop :=
  (∫ t in (0:ℝ)..T, α t) = 0 ∧ sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ

/-- Net normal volume across each controlled arc over time. -/
def Volumes (p : Densities c) (T ζ : ℝ) (α : ℝ → ℝ) : Prop :=
  ∀ I ∈ ({Ioo 0 c.L,Ioo c.d c.e} : Set (Set ℝ)),
    let flux := fun t => ∫ y in I, α t * (p.v y - p.u y)
    (∫ t in (0:ℝ)..T, flux t) = 0 ∧ ∀ t ∈ Icc 0 T, |∫ s in (0:ℝ)..t, flux s| < ζ

variable {k : ℕ}

/-- Local C¹ submersions and all finite families of continuous linear observations,
including dependent families. The same neighbourhood U is used in the conclusion. -/
def Observation (v : V Ω) (U : Set (V Ω)) (G : V Ω → EuclideanSpace ℝ (Fin k)) : Prop :=
  U ∈ 𝓝 v ∧ ((ContDiffOn ℝ 1 G U ∧ Function.Surjective (fderiv ℝ G v)) ∨
    ∃ L : V Ω →L[ℝ] EuclideanSpace ℝ (Fin k), G = ⇑L)

/-- The same solution realizes both terminal constraints and has a pressure.
Its velocity is unique on the full interval within the specified energy class. -/
def Reaches (ν T ε : ℝ) (x : L2 Ω) (F : ℝ → L2 Ω) (s : Signals)
    (v : V Ω) (U : Set (V Ω)) (G : V Ω → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ (u : Flow ν T F s) (y : V Ω), u.U 0 = x ∧ u.U T = y.val 0 ∧ WithPressure u ∧
    (∀ w : Flow ν T F s, w.U 0 = x → EqOn u.U w.U (Icc 0 T)) ∧
    y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v

/-- The time-dependent body force is F + αW. Both boundary traces vanish. -/
def InteriorGoal (W : L2 Ω) (ν T b ε : ℝ) (x : L2 Ω) (F : ℝ → L2 Ω)
    (v : V Ω) (U : Set (V Ω)) (G : V Ω → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ α, Pulse b T α ∧ Reaches ν T ε x (fun t => F t + α t • W) closedWall v U G

/-- The body force is unchanged. One and the same α drives both traces. -/
def BoundaryGoal (p : Densities c) (φ : ℝ → ℝ) (ν T b ε ζ : ℝ) (x : L2 Ω) (F : ℝ → L2 Ω)
    (v : V Ω) (U : Set (V Ω)) (G : V Ω → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ α, Pulse b T α ∧ Small T ζ α ∧ Volumes p T ζ α ∧
    Reaches ν T ε x F (wall p φ α) v U G

/-- A fixed inlet trace works for all physical data and local observations. -/
def Steers (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
  ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → L2 Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
  ∀ k : ℕ, 1 ≤ k → ∀ (v : V Ω) (U : Set (V Ω)) (G : V Ω → EuclideanSpace ℝ (Fin k)),
  Observation v U G → BoundaryGoal p φ ν T b ε ζ x F v U G

variable {ω₀ : Set Plane} {a : ℝ} {z : Plane}

/-- Curl in physical coordinates, as an L² class. -/
def CurlOf (v : V Ω) (w : Scalar Ω) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω, w x = v.val 1 x 1 - v.val 2 x 0

open Classical in
/-- The extension of an arclength function by zero outside the two open arcs. -/
def onWall (c : Arcs Ω Γ) (w : ℝ → ℝ) (x : Plane) : ℝ :=
  if h : ∃ y ∈ region c, c.ξ y = x then w h.choose else 0

/-- Reflection in the line through o with unit direction u. -/
def reflect (o u : Vec) (x : Plane) : Plane :=
  let v := (Submodule.span ℝ ({u} : Set Vec)).reflection (vector x - o) + o
  (v 0,v 1)

/-- No line reflection preserves the domain and normal profile while negating the curl. -/
def NoReflection (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ¬ ∃ o u : Vec, ∃ _ : ‖u‖ = 1, reflect o u '' Ω = Ω ∧
    (∀ x, onWall c (p.v - p.u) (reflect o u x) = onWall c (p.v - p.u) x) ∧
    ∀ x, onWall c φ (reflect o u x) = -onWall c φ x

/-! ## Reflections and independent inlet data -/

/-- Smooth inlet trace, extended by zero including at its endpoints. -/
def InletTrace (c : Arcs Ω Γ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ y ∉ Ioo 0 c.L, φ y = 0

/-- Testing the from-rest solution against a tangent velocity of constant curl one. -/
def FromRest (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∃ ν T : ℝ, 0 < ν ∧ 0 < T ∧
    ∃ (α : ℝ → ℝ) (u : Flow ν T (0 : ℝ → L2 Ω) (wall p φ α)) (z : V Ω),
    Pulse 0 T α ∧ (∫ t in (0:ℝ)..T, α t) = 0 ∧ u.U 0 = 0 ∧
    (∀ᵐ x ∂volume.restrict Ω, z.val 1 x 1 - z.val 2 x 0 = 1) ∧
    ⟪u.U T,z.val 0⟫_ℝ ≠ 0

/-- Families of controls depending smoothly in time and continuously on the
target in every derivative, with one common compact support. -/
def Family {K : Type} [TopologicalSpace K] (T b ζ : ℝ) (α : K → ℝ → ℝ) : Prop :=
  (∀ v, Pulse b T (α v) ∧ Small T ζ (α v)) ∧
  (∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo b T ∧ ∀ v, tsupport (α v) ⊆ J) ∧
  ∀ n : ℕ, Continuous (fun z : K × ℝ => iteratedDeriv n (α z.1) z.2)

/-- The selector depends on the target alone. A single strict error bound
works on the full initial ball and on the entire compact set of forces. -/
def Uniform (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
  ∀ R : ℝ, 0 < R → ∀ A : Set (V Ω), A.Nonempty → IsCompact A →
  ∀ B : Set (Lp (L2 Ω) 2 (volume.restrict (Icc (0:ℝ) T))), B.Nonempty → IsCompact B →
  ∃ α : A → ℝ → ℝ, Family T b ζ α ∧ ∃ γ < ε,
    ∀ x ∈ Solenoidal Ω, ‖x‖ ≤ R → ∀ f ∈ B, ∀ F : ℝ → L2 Ω,
      ⇑f =ᵐ[volume.restrict (Ioo 0 T)] F → ∀ v : A,
      ∃ (u : Flow ν T F (wall p φ (α v))) (y : V Ω),
        u.U 0 = x ∧ u.U T = y.val 0 ∧ ‖y - v.val‖ ≤ γ

/-- The inlet moment in the integral criterion. -/
def moment (p : Densities c) (φ : ℝ → ℝ) : ℝ :=
  ∫ y in (0:ℝ)..c.L, (y - c.L/2) * deriv p.u y * φ y

namespace Saturation

/-- Lebesgue measure on the closed time interval. The endpoints have measure zero. -/
abbrev dt (T : ℝ) := volume.restrict (Icc (0:ℝ) T)
/-- Lebesgue measure in the arclength parameters of the two controlled arcs. -/
abbrev ds (a : Arcs Ω Γ) := volume.restrict (region a)
/-- Square-integrable time paths of L² body forces. -/
abbrev Forcing (Ω : Set Plane) (T : ℝ) := Lp (L2 Ω) 2 (dt T)
/-- Square-integrable scalar traces on the two arcs over the time interval. -/
abbrev ScalarWall (a : Arcs Ω Γ) (T : ℝ) := Lp (Lp ℝ 2 (ds a)) 2 (dt T)

/-- Vorticity of a velocity jet. -/
def curl (u : Jet Ω) : Scalar Ω :=
  let component := fun i : Fin 2 =>
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).compLpL 2 (volume.restrict Ω)
  component 1 (u 1) - component 0 (u 2)

/-- The harmonic lift of the unit normal input, via its Green identity. -/
def Harmonic (p : Densities c) (Y : L2 Ω) : Prop :=
  (∃ u : Plane → Vec, ContDiff ℝ ∞ u ∧ ⇑Y =ᵐ[volume.restrict Ω] u) ∧
  (∃ j : H1 Ω, j.val 0 = Y ∧ curl j.val = 0) ∧
  ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in Ω, ⟪gradient ψ x,Y x⟫_ℝ) =
      ∫ y in region c, ψ (c.ξ y) * (p.v y - p.u y)

/-- The tangential trace is characterized on smooth Dirichlet stream fields.
For a rotated gradient its tangential component is the normal derivative. -/
def Trace (c : Arcs Ω Γ) (τ : V Ω →L[ℝ] Lp ℝ 2 (ds c)) : Prop :=
  ∀ (z : V Ω) (ψ : Plane → ℝ), ContDiff ℝ ∞ ψ → (∀ x ∈ frontier Ω, ψ x = 0) →
    ⇑(z.val 0) =ᵐ[volume.restrict Ω] turn ∘ gradient ψ →
    ⇑(τ z) =ᵐ[ds c] fun y => ⟪gradient ψ (c.ξ y),c.n y⟫_ℝ

/-- Integrated momentum uses the tangential unknown w. The full velocity
is w + Z, with Z the prescribed harmonic lift. The last term accounts for
its contribution to transport. The scalar wall signal g is independent. -/
def rate (ν : ℝ) (F Z : L2 Ω) (w z : V Ω) (g τz : Lp ℝ 2 (ds c)) : ℝ :=
  ⟪z.val 0,F⟫_ℝ - ν * ⟪curl z.val,curl w.val⟫_ℝ +
    (∑ i : Fin 2, ∫ x in Ω, ⟪z.val i.succ x,w.val 0 x i • w.val 0 x⟫_ℝ) +
    ν * ⟪g,τz⟫_ℝ - ∫ x in Ω, ⟪z.val 0 x,turn (curl w.val x • Z x)⟫_ℝ

/-- Normal Green identity for the full velocity, including its harmonic lift. -/
def Normal (p : Densities c) (r : ℝ) (v : L2 Ω) : Prop :=
  ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in Ω, ⟪gradient ψ x,v x⟫_ℝ) = ∫ y in region c, ψ (c.ξ y) * (r * (p.v y - p.u y))

/-- Variational endpoint for an independent pair of normal and curl data.
In the applications α vanishes near the endpoints, so U(T) is the full velocity. -/
def Endpoint (p : Densities c) (Y : L2 Ω) (ν T : ℝ) (x : Solenoidal Ω) (f : Forcing Ω T)
    (α : ℝ → ℝ) (g : ScalarWall c T) (y : V Ω) : Prop :=
  ∃ τ, Trace c τ ∧ ∃ (w : Lp (V Ω) 2 (dt T)) (U : ℝ → L2 Ω),
    ContinuousOn U (Icc 0 T) ∧ U 0 = x.val ∧
    (∀ t ∈ Icc 0 T, Normal p (α t) (U t + α t • Y)) ∧
    (U =ᵐ[dt T] fun t => (w t).val 0) ∧ U T = y.val 0 ∧
    ∀ z : V Ω, let R := fun r => rate (c := c) ν (f r) (α r • Y) (w r) z (g r) (τ z)
    MemLp R 2 (dt T) ∧ ∀ t ∈ Icc 0 T,
      ⟪z.val 0,U t⟫_ℝ = ⟪z.val 0,x.val⟫_ℝ + ∫ r in (0:ℝ)..t, R r

/-- Continuity of every time derivative and common compact support. -/
def Family {K : Type} [TopologicalSpace K] (T : ℝ) (A : K → ℝ → ℝ) : Prop :=
  (∀ i, Pulse 0 T (A i)) ∧ (∃ J, IsCompact J ∧ J ⊆ Ioo 0 T ∧ ∀ i, tsupport (A i) ⊆ J) ∧
  ∀ m, Continuous (fun z : K × ℝ => iteratedDeriv m (A z.1) z.2)

/-- Cumulative displacement of the normal control from time zero to t. -/
def primitive (a : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, a s

/-- The approximating family B depends only on the coefficient parameter.
Its physical flow approximates, for every member of the compact family of fluid
data, the variational endpoint with the independently prescribed curl signal. -/
def Available (p : Densities c) (Y : L2 Ω) (φ : ℝ → ℝ) {n : ℕ} (P : Fin n → ℝ → ℝ) : Prop :=
  ∀ ν T η ε : ℝ, 0 < ν → 0 < T → 0 < η → 0 < ε →
  ∀ (K L : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L],
  ∀ (X₀ : C(K,Solenoidal Ω)) (f : C(K,Forcing Ω T))
    (A : L → ℝ → ℝ) (D : Fin n → L → ℝ → ℝ),
    Family T A → (∀ i, Family T (D i)) →
    ∃ B : L → ℝ → ℝ, Family T B ∧
      (∀ i, primitive (B i) T = primitive (A i) T) ∧
      ∃ δ < η, ∃ γ < ε, (∀ i t, |primitive (B i) t - primitive (A i) t| ≤ δ) ∧
      ∀ k i, ∃ (u v : V Ω) (h : ScalarWall c T),
        (∃ m : Flow ν T (⇑(f k)) (wall p φ (B i)), m.U 0 = (X₀ k).val ∧ m.U T = u.val 0) ∧
        (∀ᵐ t ∂dt T, ⇑(h t) =ᵐ[ds c] fun r => A i t * φ r + ∑ j, D j i t * P j r) ∧
        Endpoint p Y ν T (X₀ k) (f k) (A i) h v ∧ ‖u - v‖ ≤ γ

end Saturation

/-- Theorem 7.1(ii). Every finite list supported on the same open subarc
where the inlet density has nonzero derivative is available. -/
def LocalSaturation (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∃ Y : L2 Ω, Saturation.Harmonic p Y ∧ ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < c.L ∧
    (∀ r ∈ Ioo a b, deriv p.u r ≠ 0) ∧
    ∀ n : ℕ, ∀ P : Fin n → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (P j) ∧ HasCompactSupport (P j) ∧ tsupport (P j) ⊆ Ioo a b) →
      Saturation.Available p Y φ P

/-! ## Relative smooth topology on inlet and outlet data -/

/-- Compact arclength interval used for a support constraint. -/
def wallSegment (a b : ℝ) : TopologicalSpace.Compacts ℝ := ⟨Icc a b,isCompact_Icc⟩

/-- Smooth traces supported on the closed inlet. They vanish at the endpoints
by continuity. The topology is uniform convergence of derivatives of every order. -/
abbrev InletSignal (c : Arcs Ω Γ) := 𝓓_{wallSegment 0 c.L}(ℝ,ℝ)

/-- Regard the two normalized densities as smooth functions with fixed supports. -/
def densityPair (p : Densities c) :
    InletSignal c × 𝓓_{wallSegment c.d c.e}(ℝ,ℝ) :=
  (⟨p.u,p.smooth_u,fun x hx => p.in_off x fun h => hx (Ioo_subset_Icc_self h)⟩,
   ⟨p.v,p.smooth_v,fun x hx => p.out_off x fun h => hx (Ioo_subset_Icc_self h)⟩)

/-- The relative smooth topology retains strict positivity on the open arcs and unit masses. -/
scoped instance densityTopology : TopologicalSpace (Densities c) :=
  TopologicalSpace.induced densityPair inferInstance

/-- The profile (q,φ) + t(g−f,0) at fixed mixing parameter t, driven by a
single time signal α. The order of multiplication follows the two-term flux. -/
def combinedWall (p : Densities c) (q φ : ℝ → ℝ) (t : ℝ) (α : ℝ → ℝ) : Signals where
  normal τ ψ := ∫ y in region c,
    ψ (c.ξ y) * (t * α τ * (p.v y - p.u y) + α τ * q y)
  curl τ i ψ := ∫ y in region c, ψ (c.ξ y) * c.n y i * (α τ * φ y)

/-- Admissibility means a strict common sign on both open arcs. -/
def Allowed (p : Densities c) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ y ∈ region c, 0 < t + q y / (p.v y - p.u y)) ∨
  (∀ y ∈ region c, t + q y / (p.v y - p.u y) < 0)

/-- Exact observations for individual data and uniform approximate control
for compact target and forcing families with the same spatial combination. -/
def Combined (p : Densities c) (q φ : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
  (∀ x ∈ Solenoidal Ω, ∀ F : ℝ → L2 Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ k : ℕ, 1 ≤ k → ∀ (v : V Ω) (U : Set (V Ω)) (G : V Ω → EuclideanSpace ℝ (Fin k)),
      Observation v U G → ∃ α, Pulse b T α ∧ Small T ζ α ∧
      ∃ (u : Flow ν T F (combinedWall p q φ t α)) (y : V Ω),
        u.U 0 = x ∧ u.U T = y.val 0 ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) ∧
  ∀ R : ℝ, 0 < R → ∀ A : Set (V Ω), A.Nonempty → IsCompact A →
  ∀ B : Set (Lp (L2 Ω) 2 (volume.restrict (Icc (0:ℝ) T))), B.Nonempty → IsCompact B →
  ∃ α : A → ℝ → ℝ, Family T b ζ α ∧ ∃ γ < ε,
    ∀ x ∈ Solenoidal Ω, ‖x‖ ≤ R → ∀ f ∈ B, ∀ F : ℝ → L2 Ω,
      ⇑f =ᵐ[volume.restrict (Ioo 0 T)] F → ∀ v : A,
      ∃ (u : Flow ν T F (combinedWall p q φ t (α v))) (y : V Ω),
        u.U 0 = x ∧ u.U T = y.val 0 ∧ ‖y - v.val‖ ≤ γ

/-- Mean velocity on a subregion. For a null set the expression is zero. -/
def meanVelocity (D : Set Plane) (v : V Ω) : Vec :=
  (volume.real D)⁻¹ • ∫ x in D, v.val 0 x

/-- Finite combinations of kinetic energy, enstrophy and mean velocity.
Regions may overlap. A and B weight each output separately. -/
def readings {n : ℕ} (D : Fin n → Set Plane) (A B : Fin n → EuclideanSpace ℝ (Fin k))
    (P : Fin n → Vec →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : V Ω) : EuclideanSpace ℝ (Fin k) :=
  ∑ i, ((1 / 2 * ∫ x in D i, ‖v.val 0 x‖ ^ 2) • A i +
    (1 / 2 * ∫ x in D i, |Saturation.curl v.val x| ^ 2) • B i + P i (meanVelocity (D i) v))

end PlanarControl.Bounded
end

/-! # Periodic control by a single fixed three-vortex force -/

@[expose] public noncomputable section
namespace PlanarControl.Flat
open Set MeasureTheory
open scoped ComplexConjugate ContDiff

/-! ## The physical torus and its Fourier Sobolev spaces -/

/-- The period of each coordinate, also the square root of the cell area. -/
def period : ℝ := 2 * Real.pi
/-- The positive period determines the circle group in each coordinate. -/
scoped instance period_pos : Fact (0 < period) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
/-- The two-dimensional flat torus. -/
abbrev Torus := Fin 2 → AddCircle period
/-- Cartesian coordinates, also used for real velocities. -/
abbrev Plane := ℝ × ℝ
/-- The quotient map. -/
def project (x : Plane) : Torus := ![(x.1 : AddCircle period), (x.2 : AddCircle period)]
/-- A representative at which to differentiate periodic lifts. -/
def rep (q : Torus) : Plane := ((q 0).out, (q 1).out)
/-- Probability Haar measure, so integration gives the spatial average. -/
def haar : Measure Torus := Measure.pi (fun _ : Fin 2 => @AddCircle.haarAddCircle period inferInstance)
/-- The product Haar measure gives the whole torus mass one. -/
scoped instance haar_probability : IsProbabilityMeasure haar := by unfold haar; infer_instance
/-- Two complex L² components. The reality condition is imposed on all physical data. -/
abbrev L2 := PiLp 2 (fun _ : Fin 2 => Lp ℂ 2 haar)
/-- Coordinate components of a real planar vector. -/
def comp (v : Plane) : Fin 2 → ℝ := ![v.1, v.2]
/-- Cartesian directions for spatial derivatives. -/
def axis : Fin 2 → Plane := ![(1, 0), (0, 1)]
/-- Real continuous fields viewed as equivalence classes. -/
def toL2 (v : C(Torus, Plane)) : L2 :=
  WithLp.toLp 2 (fun i =>
    (⟨fun q => (comp (v q) i : ℂ), by
      fin_cases i
      · exact Complex.continuous_ofReal.comp v.continuous.fst
      · exact Complex.continuous_ofReal.comp v.continuous.snd⟩ : C(Torus, ℂ)).toLp 2 haar ℂ)
/-- Both components are real almost everywhere. -/
def IsReal (u : L2) : Prop := ∀ i, ∀ᵐ q ∂haar, conj (u i q) = u i q
/-- The spatial average of an L² field. -/
def mean (u : L2) : Fin 2 → ℂ := fun i => ∫ q, u i q ∂haar
/-- Real L² velocities with distributional divergence zero. Constants are allowed. -/
def Velocity (u : L2) : Prop :=
  IsReal u ∧ ∀ φ : C(Torus, ℂ), ContDiff ℝ ∞ (fun x => φ (project x)) →
    (∑ i : Fin 2, ∫ q, conj (fderiv ℝ (fun x => φ (project x)) (rep q) (axis i)) * u i q ∂haar) = 0
/-- Fourier coefficient at the integer wave vector k. -/
def coeff (u : L2) (k : ℤ × ℤ) (i : Fin 2) : ℂ :=
  ∫ q : Torus, conj (fourier k.1 (q 0) * fourier k.2 (q 1)) * u i q ∂haar
/-- Squared frequency in the physical coordinates. -/
def freqSq (k : ℤ × ℤ) : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2
/-- Weighted energy of a Fourier mode. -/
def mode (r : ℕ) (u : L2) (k : ℤ × ℤ) : ℝ :=
  (1 + freqSq k) ^ r * ∑ i : Fin 2, ‖coeff u k i‖ ^ 2
/-- Membership in Hʳ. -/
def MemHs (r : ℕ) (u : L2) : Prop := Summable (mode r u)
/-- The Hʳ norm with ordinary area measure, used only on summable data. -/
def hsNorm (r : ℕ) (u : L2) : ℝ := period * Real.sqrt (∑' k, mode r u k)
/-- The space Vʳ. -/
def V (r : ℕ) : Set L2 := {u | Velocity u ∧ MemHs r u}
/-- Square integrability in time with values in Hʳ. -/
def MemL2Hs (r : ℕ) (T : ℝ) (f : ℝ → L2) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Icc 0 T)) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), MemHs r (f t)) ∧
  Integrable (fun t => hsNorm r (f t) ^ 2) (volume.restrict (Icc 0 T))

/-! ## The local observation map

Functions on Vʳ are written with domain L². Only values on Vʳ are used.
The derivative and its continuity are measured in the Hʳ norm.
-/

/-- Relative openness inside Vʳ with its Sobolev norm. -/
def OpenIn (r : ℕ) (U : Set L2) : Prop :=
  ∀ x ∈ U, x ∈ V r ∧ ∃ δ > 0, ∀ y ∈ V r, hsNorm r (y-x) < δ → y ∈ U
/-- A continuous real linear map on Vʳ. -/
def BoundedLinear {k : ℕ} (r : ℕ) (L : L2 → Fin k → ℝ) : Prop :=
  (∀ x ∈ V r, ∀ y ∈ V r, L (x+y) = L x + L y) ∧
  (∀ c : ℝ, ∀ x ∈ V r, L (c • x) = c • L x) ∧
  ∃ K : ℝ, ∀ x ∈ V r, ‖L x‖ ≤ K * hsNorm r x
/-- A C¹ map on U whose derivative at v is onto even on mean-zero variations.
The first estimate is Fréchet differentiability, the second is operator-norm continuity. -/
def RegularObservation {k : ℕ} (r : ℕ) (U : Set L2) (v : L2) (G : L2 → Fin k → ℝ) : Prop :=
  ∃ D : L2 → L2 → Fin k → ℝ, (∀ x ∈ U, BoundedLinear r (D x)) ∧
    (∀ x ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ U, hsNorm r (y-x) < δ →
      ‖G y - G x - D x (y-x)‖ ≤ ε * hsNorm r (y-x) ∧
      ∀ w ∈ V r, ‖D y w - D x w‖ ≤ ε * hsNorm r w) ∧
    ∀ z, ∃ w ∈ V r, mean w = 0 ∧ D v w = z

/-! ## The physical weak equation and pressure -/

/-- Periodic lift to Cartesian coordinates. -/
def lift (φ : C(Torus, Plane)) : Plane → Plane := fun x => φ (project x)
/-- Physical divergence. -/
def divergence (φ : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ (fun y => (φ y).1) x (1, 0) + fderiv ℝ (fun y => (φ y).2) x (0, 1)
/-- Componentwise negative Laplacian on smooth tests. -/
def negLap (φ : Plane → Plane) (x : Plane) : Plane :=
  (-(fderiv ℝ (fun y => fderiv ℝ (fun z => (φ z).1) y (1, 0)) x (1, 0) +
      fderiv ℝ (fun y => fderiv ℝ (fun z => (φ z).1) y (0, 1)) x (0, 1)),
   -(fderiv ℝ (fun y => fderiv ℝ (fun z => (φ z).2) y (1, 0)) x (1, 0) +
      fderiv ℝ (fun y => fderiv ℝ (fun z => (φ z).2) y (0, 1)) x (0, 1)))
/-- Real L² pairing with normalized measure. -/
def pair (u v : L2) : ℝ := (inner ℂ u v).re
/-- Pairing of forcing, viscosity and negative convection with a smooth periodic test. -/
def rhs (ν : ℝ) (u h : L2) (φ : C(Torus, Plane)) : ℝ :=
  pair h (toL2 φ) - ν * (∑ i : Fin 2, ∫ q, (u i q).re * comp (negLap (lift φ) (rep q)) i ∂haar) +
  ∑ i : Fin 2, ∑ j : Fin 2, ∫ q, (u i q).re * (u j q).re *
    comp (fderiv ℝ (lift φ) (rep q) (axis j)) i ∂haar
/-- Squared L² seminorm of the spatial gradient. -/
def dissipation (u : L2) : ℝ :=
  ∑' k : ℤ × ℤ, freqSq k * ∑ i : Fin 2, ‖coeff u k i‖ ^ 2
/-- Continuous energy solution, with momentum tested against all solenoidal fields. -/
def Energy (ν T : ℝ) (x : L2) (h u : ℝ → L2) : Prop :=
  u 0 = x ∧ ContinuousOn u (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, Velocity (u t)) ∧ MemL2Hs 1 T u ∧
  (∀ φ : C(Torus, Plane), ContDiff ℝ ∞ (lift φ) → (∀ x, divergence (lift φ) x = 0) →
    IntegrableOn (fun s => rhs ν (u s) (h s) φ) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, pair (u t) (toL2 φ) = pair (u 0) (toL2 φ) +
      ∫ s in (0:ℝ)..t, rhs ν (u s) (h s) φ) ∧
  IntegrableOn (fun t => dissipation (u t)) (Icc 0 T) ∧
  IntegrableOn (fun t => pair (h t) (u t)) (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T, ‖u t‖ ^ 2 + 2 * ν * (∫ s in (0:ℝ)..t, dissipation (u s)) =
    ‖x‖ ^ 2 + 2 * (∫ s in (0:ℝ)..t, pair (h s) (u s))
/-- Smooth scalar pressure tests in coordinates scaled to the unit cell. -/
def tests : Submodule ℝ (Plane → ℝ) where
  carrier := {q | ContDiff ℝ ∞ q ∧ ∀ x (n : ℤ × ℤ), q (x + (1 * (n.1 : ℝ), 1 * (n.2 : ℝ))) = q x}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x k => congrArg₂ (· + ·) (hf.2 x k) (hg.2 x k)⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1, fun x k => congrArg (fun z : ℝ => c • z) (hf.2 x k)⟩
/-- Zero-mean distributional pressure of order at most three. The divergence term uses
physical derivatives before rescaling. The momentum equation now tests all smooth fields. -/
def Pressure (ν T : ℝ) (u h : ℝ → L2) (p : ℝ → tests →ₗ[ℝ] ℝ) : Prop :=
  (∀ t, ∃ C ≥ 0, ∀ (q : tests) M, 0 ≤ M →
    (∀ j : ℕ, j ≤ 3 → ∀ x ∈ Icc (0 : Plane) (1,1), ‖iteratedFDeriv ℝ j (q : Plane → ℝ) x‖ ≤ M) →
    ‖p t q‖ ≤ C * M) ∧
  (∀ t (a : ℝ), p t ⟨fun _ => a,contDiff_const,fun _ _ => rfl⟩ = 0) ∧
  (∀ q, IntegrableOn (fun t => p t q) (Icc 0 T)) ∧
  ∀ φ : C(Torus, Plane), ContDiff ℝ ∞ (lift φ) → ∃ q : tests,
    (∀ x : Plane, (q : Plane → ℝ) (period⁻¹ • x) = divergence (lift φ) x) ∧
    IntegrableOn (fun t => rhs ν (u t) (h t) φ + p t q) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, pair (u t) (toL2 φ) = pair (u 0) (toL2 φ) +
      ∫ s in (0:ℝ)..t, rhs ν (u s) (h s) φ + p s q
/-- Hᵐ continuity and square-integrable Hᵐ⁺¹ regularity away from the initial time. -/
def Regular (m : ℕ) (T : ℝ) (u : ℝ → L2) : Prop :=
  ∀ c ∈ Ioc (0:ℝ) T,
    (∀ t ∈ Icc c T, MemHs m (u t) ∧ ContinuousWithinAt (fun s => hsNorm m (u s - u t)) (Icc c T) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc c T), MemHs (m+1) (u t)) ∧
    IntegrableOn (fun t => hsNorm (m+1) (u t) ^ 2) (Icc c T)
/-- The unique energy solution and its normalized pressure, unique a.e. on each test. -/
def Solves (ν T : ℝ) (r : ℕ) (x : L2) (h u : ℝ → L2) : Prop :=
  Energy ν T x h u ∧ (∀ w, Energy ν T x h w → EqOn u w (Icc 0 T)) ∧ Regular (max 1 r) T u ∧
  ∃ p, Pressure ν T u h p ∧ ∀ p', Pressure ν T u h p' →
    ∀ q, (fun t => p t q) =ᵐ[volume.restrict (Icc 0 T)] (fun t => p' t q)

/-! ## Three vortices in an orthogonal flat chart -/

/-- Euclidean radius. -/
def radius (x : Plane) := Real.sqrt (x.1^2 + x.2^2)
/-- Closed disk in the torus. -/
def disk (z : Plane) (R : ℝ) : Set Torus := (fun x : Plane => project (z+x)) '' {x | radius x ≤ R}
/-- Admissible chart with closed disk inside the prescribed region. -/
def Chart (ω₀ : Set Torus) (z : Plane) (a : ℝ) : Prop :=
  0 < a ∧ InjOn project {x : Plane | radius (x-z) ≤ 3*a} ∧ disk z (3*a) ⊆ ω₀
/-- Angular cutoff. Here expNegInvGlue is exp(−1/t) for t > 0 and zero otherwise. -/
def cutoff (b B s : ℝ) := expNegInvGlue (B-s) / (expNegInvGlue (B-s) + expNegInvGlue (s-b))
/-- The velocity of rotation of the point x at angular speed h. -/
def spin (h : ℝ) (x : Plane) : Plane := (-h * x.2, h * x.1)
/-- The prescribed three vortices in local coordinates. -/
def vortices (a : ℝ) (x : Plane) : Plane :=
  let y := x - (a,0)
  let z := x - (a/2,a * Real.sqrt 3/2)
  spin (cutoff (2*a) (5*a/2) (radius x)) x + (spin (cutoff (a/20) (a/10) (radius y)) y +
    spin (expNegInvGlue (1 - radius z ^ 2 / (a/1000)^2)) z)
/-- Orthogonal chart axes, including orientation-reversing choices. -/
def axes (e : ℂ ≃ₗᵢ[ℝ] ℂ) (x : Plane) : Plane :=
  Complex.equivRealProdCLM (e (Complex.equivRealProdCLM.symm x))
/-- The same chart acts on positions and velocities. Extend by zero off the disk. -/
def Formula (e : ℂ ≃ₗᵢ[ℝ] ℂ) (W : C(Torus, Plane)) (z : Plane) (a : ℝ) : Prop :=
  (∀ x : Plane, radius x ≤ 3*a → lift W (z + axes e x) = axes e (vortices a x)) ∧
  (∀ q ∉ disk z (3*a), W q = 0)

/-! ## Finite Fourier controls on the torus -/

/-- Both real phases at every frequency k. The vector factor is Jk and
the angle is k·x in physical coordinates of period 2π. -/
def FourierModes (Z : Set (ℤ × ℤ)) (P : Z × Bool → C(Torus, Plane)) : Prop :=
  ∀ (k : Z) (b : Bool) (x : Plane),
    let θ := (k.val.1 : ℝ) * x.1 + (k.val.2 : ℝ) * x.2
    lift (P (k,b)) x = (if b then Real.sin θ else Real.cos θ) •
      (((-k.val.2 : ℤ) : ℝ), (k.val.1 : ℝ))

end PlanarControl.Flat
