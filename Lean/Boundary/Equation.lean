module

public import Boundary.Spatial
public import Boundary.GatePair
public import Boundary.Schedule

/-!
# The forced velocity equation and the two boundary traces

The boundary arc has a positive smooth speed in the coordinate y. Both profiles in physical
arclength are divided by that speed, which cancels the surface Jacobian in
Green's formulas. The velocity trace is imposed against gradients, and the
vorticity trace against scalar tests that can meet any part of the wall.

The momentum equation is tested in the interior against solenoidal vector
fields, with a separate time test. This removes the pressure. The given
force is paired directly with the test field on the entire time interval.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]


noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace LocalizedBoundary.Spatial

/-- Convert the product coordinates to the Euclidean vector used for arclength. -/
def vector (v : Plane) : Vec :=
  v.1 • EuclideanSpace.single 0 (1 : ℝ) + v.2 • EuclideanSpace.single 1 (1 : ℝ)

/-- A smooth coordinate on a subarc, affine in arclength on the inlet.
The outward normal is computed from a local defining function negative in Ω. -/
structure Chart (Ω Γ : Set Plane) where
  ξ : ℝ → Plane
  L : ℝ
  n : ℝ → Vec
  L_pos : 0 < L
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) ξ (Ioo 0 5)
  inj : InjOn ξ (Ioo 0 5)
  rate : ℝ → ℝ
  rate_pos : ∀ y, 0 < rate y
  rate_smooth : ContDiff ℝ (⊤ : ℕ∞) rate
  rate_inlet : ∀ y ∈ Icc (1:ℝ) 2, rate y = L
  speed : ∀ y ∈ Ioo (0 : ℝ) 5, ‖vector (deriv ξ y)‖ = rate y
  image : MapsTo ξ (Ioo 0 5) Γ
  wall : Γ ⊆ frontier Ω
  normal : ∀ y ∈ Ioo (0 : ℝ) 5, ∃ ρ : Plane → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ρ ∧ ρ (ξ y) = 0 ∧ gradient ρ (ξ y) ≠ 0 ∧
    (∀ᶠ x in 𝓝 (ξ y), x ∈ Ω ↔ ρ x < 0) ∧
    n y = ‖gradient ρ (ξ y)‖⁻¹ • gradient ρ (ξ y)
  normal_smooth : ContDiffOn ℝ (⊤ : ℕ∞) n (Ioo 0 5)

variable {Ω Γ : Set Plane}

/-- Constant-speed charts recover normalized arclength on the whole arc. -/
def Chart.Uniform (c : Chart Ω Γ) : Prop := ∀ y, c.rate y = c.L

omit spatialPair in
theorem Chart.norm_normal (c : Chart Ω Γ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 5) :
    ‖c.n y‖ = 1 := by
  obtain ⟨ρ, _, _, h, _, hn⟩ := c.normal y hy
  rw [hn, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

omit spatialPair in
theorem Chart.interior_test (c : Chart Ω Γ) {q : Plane → ℝ} (hq : Continuous q)
    (hs : tsupport q ⊆ Ω) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 5) : q (c.ξ y) = 0 := by
  apply Function.notMem_support.mp
  intro h
  have hi := interior_maximal ((subset_tsupport q).trans hs) hq.isOpen_support h
  exact disjoint_left.mp disjoint_interior_frontier hi (c.wall (c.image hy))

/-- The two physical boundary values at the point ξ(y), with amplitudes a,d. -/
def Chart.trace (c : Chart Ω Γ) (a d y : ℝ) : ℝ × ℝ :=
  (c.rate y)⁻¹ • (a • GatePair.P₁ y + d • GatePair.P₂ y)

theorem Chart.trace_times_speed (c : Chart Ω Γ) (a d y : ℝ) :
    c.rate y • c.trace a d y = a • GatePair.P₁ y + d • GatePair.P₂ y := by
  rw [Chart.trace, smul_smul, mul_inv_cancel₀ (c.rate_pos y).ne', one_smul]

theorem Chart.vorticity_times_speed (c : Chart Ω Γ) (a d y : ℝ) :
    c.rate y * (c.trace a d y).2 = d * GatePair.trace y := by
  have h := congrArg Prod.snd (c.trace_times_speed a d y)
  simpa [GatePair.P₁, GatePair.P₂] using h

/-- The distributional divergence and the prescribed normal velocity.
Scalar tests range over the entire plane, including the uncontrolled wall. -/
def NormalTrace (c : Chart Ω Γ) (a d : ℝ) (u : H Ω) : Prop :=
  ∀ q : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q →
    (∫ x in Ω, ⟪gradient q x, u x⟫_ℝ) =
      ∫ y in Ioo (0 : ℝ) 5, q (c.ξ y) * (a • GatePair.P₁ y + d • GatePair.P₂ y).1

theorem normalTrace_zero_iff (c : Chart Ω Γ) (u : H Ω) :
    NormalTrace c 0 0 u ↔ u ∈ Solenoidal Ω := by
  simp [NormalTrace, mem_solenoidal_iff]

abbrev Scalar (Ω : Set Plane) := Lp ℝ 2 (volume.restrict Ω)

/-- The curl is the second component of D₁u minus the first component of D₂u. -/
def IsCurl (u : H1 Ω) (ω : Scalar Ω) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω, ω x = (u.val 1 x) 1 - (u.val 2 x) 0

/-- With tests supported in Ω this is the weak derivative identity.
Allowing arbitrary ambient tests also prescribes the trace of ω, including
its vanishing on the uncontrolled wall. -/
def VorticityTrace (c : Chart Ω Γ) (d : ℝ) (ω : Scalar Ω) (Dω : Fin 2 → Scalar Ω) : Prop :=
  ∀ (i : Fin 2) (q : Plane → ℝ), ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q →
    (∫ x in Ω, ω x * fderiv ℝ q x (axis i) + Dω i x * q x) =
      ∫ y in Ioo (0 : ℝ) 5, q (c.ξ y) * c.n y i * (d * GatePair.trace y)

theorem NormalTrace.divergence_free {c : Chart Ω Γ} {a d : ℝ} {u : H Ω}
    (h : NormalTrace c a d u) (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hk : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    (∫ x in Ω, ⟪gradient q x, u x⟫_ℝ) = 0 := by
  rw [h q hq hk]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  rw [c.interior_test hq.continuous hs hy, zero_mul]

theorem VorticityTrace.weak_derivative {c : Chart Ω Γ} {d : ℝ} {ω : Scalar Ω}
    {Dω : Fin 2 → Scalar Ω} (h : VorticityTrace c d ω Dω) (i : Fin 2) (q : Plane → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hk : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    (∫ x in Ω, ω x * fderiv ℝ q x (axis i) + Dω i x * q x) = 0 := by
  rw [h i q hq hk]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  rw [c.interior_test hq.continuous hs hy, zero_mul, zero_mul]

/-- Divergence computed in Cartesian coordinates. -/
def divergence (φ : Plane → Vec) (x : Plane) : ℝ :=
  ∑ i : Fin 2, (fderiv ℝ φ x (axis i)) i

/-- Integrand for the momentum equation after integration by parts in time
and space. Both occurrences of the velocity use the same field. -/
def residual (ν : ℝ) (U : H Ω) (u : H1 Ω) (F : H Ω)
    (φ : Plane → Vec) (χ : ℝ → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  -deriv χ t * ⟪U x, φ x⟫_ℝ + χ t *
    ((∑ i : Fin 2, (ν * ⟪u.val i.succ x, fderiv ℝ φ x (axis i)⟫_ℝ -
      U x i * ⟪U x, fderiv ℝ φ x (axis i)⟫_ℝ)) - ⟪F x, φ x⟫_ℝ)

/-- The distributional Navier–Stokes equation against separated tests.
We include integrability explicitly so a divergent integral cannot certify
the weak equation by Lean's default integral value. -/
def Momentum (ν b : ℝ) (U : ℝ → H Ω) (u : ℝ → H1 Ω) (F : ℝ → H Ω) : Prop :=
  ∀ φ : Plane → Vec, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ x, divergence φ x = 0) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ioo 0 b →
    let R := fun t => residual ν (U t) (u t) (F t) φ χ t
    (∀ᵐ t ∂volume.restrict (Ioo 0 b), IntegrableOn (R t) Ω) ∧
    IntegrableOn (fun t => ∫ x in Ω, R t x) (Ioo 0 b) ∧
    (∫ t in Ioo 0 b, ∫ x in Ω, R t x) = 0

/-- Energy regularity from time zero, with strong vorticity regularity on
each positive-time subinterval. Initial velocities need only lie in L². -/
structure Solution (c : Chart Ω Γ) (ν b : ℝ) (F : ℝ → H Ω) (α β : ℝ → ℝ) where
  U : ℝ → H Ω
  u : ℝ → H1 Ω
  ω : ℝ → Scalar Ω
  Dω : Fin 2 → ℝ → Scalar Ω
  continuous : ContinuousOn U (Icc 0 b)
  energy : MemLp u 2 (volume.restrict (Ioo 0 b))
  value : ∀ t ∈ Ioc 0 b, (u t).val 0 = U t
  curl : ∀ t ∈ Ioc 0 b, IsCurl (u t) (ω t)
  curl_continuous : ContinuousOn ω (Ioc 0 b)
  curl_energy : ∀ a : ℝ, 0 < a → ∀ i, MemLp (Dω i) 2 (volume.restrict (Ioo a b))
  momentum : Momentum ν b U u F
  normal : ∀ t ∈ Icc 0 b, NormalTrace c (α t) (β t) (U t)
  vorticity : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
    VorticityTrace c (β t) (ω t) (fun i => Dω i t)

/-- A trajectory starting at the given datum and ending at y, with the
specified force and the two scalar control signals. -/
def Endpoint (c : Chart Ω Γ) (ν b : ℝ) (u₀ : H Ω) (F : ℝ → H Ω) (α β : ℝ → ℝ)
    (y : H Ω) : Prop :=
  ∃ s : Solution c ν b F α β, s.U 0 = u₀ ∧ s.U b = y

variable {c : Chart Ω Γ} {ν b : ℝ} {u₀ y : H Ω} {F : ℝ → H Ω} {α β : ℝ → ℝ}

theorem Endpoint.tangent (h : Endpoint c ν b u₀ F α β y)
    (hb : 0 < b) (ha : α b = 0) (hd : β b = 0) : y ∈ Solenoidal Ω := by
  obtain ⟨s, _, hs⟩ := h
  have hn := s.normal b ⟨hb.le, le_rfl⟩
  rwa [ha, hd, hs, normalTrace_zero_iff] at hn

theorem Endpoint.strong (h : Endpoint c ν b u₀ F α β y)
    (hb : 0 < b) (ha : α b = 0) (hd : β b = 0) : ∃ z : X Ω, val Ω z = y := by
  have ht := h.tangent hb ha hd
  obtain ⟨s, _, hs⟩ := h
  have hv := (s.value b ⟨hb, le_rfl⟩).trans hs
  refine ⟨⟨(s.u b).val, (s.u b).property, ?_⟩, hv⟩
  change (s.u b).val 0 ∈ Solenoidal Ω
  exact hv.symm ▸ ht

omit spatialPair in
/-- Continuity forces a signal to vanish at the right endpoint of its support. -/
theorem signal_at_exit {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hs : tsupport f ⊆ Icc a b) : f b = 0 := by
  have hi := interior_maximal ((subset_tsupport f).trans hs) hf.isOpen_support
  rw [interior_Icc] at hi
  exact Function.notMem_support.mp fun h => (lt_irrefl b) (hi h).2

/-- This applies at the exit of the last cycle, before a free smoothing interval. -/
theorem Endpoint.strong_of_schedule (h : Endpoint c ν b u₀ F α β y) (hb : 0 < b)
    {ρ : ℝ → ℝ} {a : ℝ × ℝ → ℝ} {S δ : ℝ} {n : ℕ}
    (hs : IsSchedule ρ a S b δ n α β) : ∃ z : X Ω, val Ω z = y :=
  h.strong hb (signal_at_exit hs.smooth_left.continuous hs.support_left)
    (signal_at_exit hs.smooth_right.continuous hs.support_right)

end LocalizedBoundary.Spatial
