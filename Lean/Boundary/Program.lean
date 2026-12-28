module

public import Boundary.Transit
public import Boundary.Curl
public import Boundary.Reduction
public import Boundary.Density

/-!
# The controls associated to an affine family of terminal vorticities

The chart has constant speed L, so the physical inlet profile at ξ(y)
is f(y)/L. The time in the flow coordinates is independent of the
subsequent compression. We construct the desired inflow by going backwards
from the target, and use its primitive to produce a common first signal
and a smooth family of second signals.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Harmonic flow data needed for the steady inlet coordinates. The
existence and nonvanishing of this field are analytic hypotheses. -/
structure SteadyFlow (c : Chart Ω Γ) where
  Z : Plane → Plane
  potential : Plane → ℝ
  Φ : ℝ → Plane → Plane
  gradient : ∀ x ∈ closure Ω, HasFDerivAt potential (Transit.dot (Z x)) x
  continuous : ContinuousOn Z (closure Ω)
  nonzero : ∀ x ∈ closure Ω, Z x ≠ 0
  identity : ∀ z, Φ 0 z = z
  group : ∀ s t z, Φ (s+t) z = Φ s (Φ t z)
  integral_curve : ∀ z t, HasDerivAt (fun r => Φ r z) (Z (Φ t z)) t
  first_contact : ∀ z ∈ frontier Ω, ∀ a : ℝ, 0 < a →
    (∀ s ∈ Ioc 0 a, Φ s z ∈ Ω) → z ∈ c.ξ '' Ioo 1 2
  regular : ∀ u : Plane, u.2 ∈ Ioo (1:ℝ) 2 → ContinuousAt (Transit.entrance Φ c.ξ) u
  inward : ∀ y ∈ Ioo (1:ℝ) 2, ∀ᶠ u : Plane in 𝓝 (0,y),
    0 < u.1 → Transit.entrance Φ c.ξ u ∈ Ω
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Transit.entrance Φ c.ξ)
    (Transit.strip Ω (Ioo 1 2) Φ c.ξ)
  jacobian : ∀ u ∈ Transit.strip Ω (Ioo 1 2) Φ c.ξ,
    |LinearMap.det (fderiv ℝ (Transit.entrance Φ c.ξ) u).toLinearMap| =
      GatePair.cut u.2 * GatePair.f u.2

variable {c : Chart Ω Γ} (flow : SteadyFlow c)

abbrev SteadyFlow.region := Transit.strip Ω (Ioo 1 2) flow.Φ c.ξ

theorem SteadyFlow.coordinates (hΩ : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hne : Ω.Nonempty) :
    IsOpen flow.region ∧ BijOn (Transit.entrance flow.Φ c.ξ) flow.region Ω ∧
      ∃ S : ℝ, 0 < S ∧ ∀ u ∈ flow.region, u.1 < S := by
  have sub : Ioo (1:ℝ) 2 ⊆ Ioo (0:ℝ) 5 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hwall : ∀ y ∈ Ioo (1:ℝ) 2, c.ξ y ∈ frontier Ω :=
    fun _ hy => c.wall (c.image (sub hy))
  have hout : ∀ y ∈ Ioo (1:ℝ) 2, c.ξ y ∉ Ω := by
    intro y hy
    simpa [hΩ.interior_eq] using (hwall y hy).2
  exact ⟨Transit.isOpen_strip hΩ isOpen_Ioo flow.regular flow.inward,
    Transit.entrance_bijOn hΩ hk flow.gradient flow.continuous flow.nonzero
      flow.identity flow.group flow.integral_curve (c.inj.mono sub) hout flow.first_contact,
    Transit.exists_final_time hk hne flow.gradient flow.continuous flow.nonzero
      flow.identity flow.integral_curve (fun y hy => (hwall y hy).1)⟩

theorem SteadyFlow.nonsingular (u : Plane) (hu : u ∈ flow.region) :
    LinearMap.det (fderiv ℝ (Transit.entrance flow.Φ c.ξ) u).toLinearMap ≠ 0 := by
  have h := GatePair.cut_mem hu.2.1
  exact abs_pos.mp ((mul_pos (lt_trans (by norm_num) h.1)
    (GatePair.f_pos _ hu.2.1)).trans_eq (flow.jacobian u hu).symm)

def inlet (c : Chart Ω Γ) (y : ℝ) := GatePair.f y / c.L

theorem inlet_smooth (c : Chart Ω Γ) : ContDiff ℝ (⊤ : ℕ∞) (inlet c) :=
  GatePair.f_smooth.div_const _

theorem inlet_pos (c : Chart Ω Γ) (y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) :
    0 < inlet c y := div_pos (GatePair.f_pos _ hy) c.L_pos

def inletCurl (c : Chart Ω Γ) (y : ℝ) := GatePair.trace y / c.L

theorem inletCurl_smooth (c : Chart Ω Γ) : ContDiff ℝ (⊤ : ℕ∞) (inletCurl c) :=
  GatePair.trace_smooth.div_const _

/-- The regular family here takes its values in the subspace itself. -/
def shifted (s : TestSpace Ω) (R : E →L[ℝ] TestSpace Ω) : E →ᵃ[ℝ] TestSpace Ω :=
  AffineMap.mk' (fun p => s + R p) R.toLinearMap 0
    (fun p => by simp [vsub_eq_sub, vadd_eq_add, add_comm])

def desired (S : ℝ) (s : TestSpace Ω) (R : E →L[ℝ] TestSpace Ω) :
    E →ᵃ[ℝ] (Plane → ℝ) :=
  ((Transit.inflowLinear S Ω (Ioo 1 2) flow.Φ c.ξ).comp
    (representative Ω)).toAffineMap.comp (shifted s R)

/-- A single scale S works for the entire affine family, including
the translated directions needed to correct observations. -/
structure InflowProgram (S : ℝ) (s : TestSpace Ω) (R : E →L[ℝ] TestSpace Ω)
    (a : E →ᵃ[ℝ] (Plane → ℝ)) : Prop where
  reach : ∀ u ∈ flow.region, u.1 < S
  terminal : ∀ p x, x ∈ Ω → ∃ t ∈ Ioo 0 S, ∃ y ∈ Ioo (1:ℝ) 2,
    (S-t,y) ∈ flow.region ∧ flow.Φ (S-t) (c.ξ y) = x ∧
      desired flow S s R p (t,y) = representative Ω (s + R p) x
  smooth : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (a p)
  joint : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × Plane => a p.1 p.2)
  support : ∀ p, tsupport (a p) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)
  retained : ∀ p t, ∀ y ∈ Ioo (1:ℝ) 2,
    inletCurl c y * (∫ x in (0:ℝ)..GatePair.cut y, a p (t,x)) =
      GatePair.cut y * desired flow S s R p (t,y)

theorem program_exists (standard : GatePair.extra = none) (hΩ : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hne : Ω.Nonempty) (s : TestSpace Ω) (R : E →L[ℝ] TestSpace Ω) :
    ∃ S : ℝ, 0 < S ∧ ∃ a : E →ᵃ[ℝ] (Plane → ℝ), InflowProgram flow S s R a := by
  obtain ⟨ho, hbij, S, hS, htime⟩ := flow.coordinates hΩ hk hne
  let B := desired flow S s R
  have data (p : E) : ContDiff ℝ (⊤ : ℕ∞) (B p) ∧ HasCompactSupport (B p) ∧
      tsupport (B p) ⊆ Ioo 0 S ×ˢ Ioo 1 2 := by
    obtain ⟨hw, hc, hs, _⟩ := representative_spec hΩ (s + R p)
    exact Transit.smooth_inflow ho hbij flow.smooth flow.nonsingular htime hw hc hs
  have hB := fun p => (data p).1
  have hs := fun p => (data p).2.2
  obtain ⟨a, ha⟩ := pulseSignal_family_affine (inlet_smooth c) (inlet_pos c) B hB hs
  refine ⟨S, hS, a, htime, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x hx
    exact Transit.terminal_value hbij htime (representative Ω (s + R p)) hx
  · intro p
    rw [ha]
    exact pulseSignal_smooth (inlet_smooth c) (inlet_pos c) (hB p) (hs p)
  · simp_rw [ha]
    exact pulseSignal_joint_smooth (inlet_smooth c) (inlet_pos c) B hB hs
  · intro p
    rw [ha]
    exact pulseSignal_localized _ (hs p)
  · intro p t y hy
    rw [ha]
    have h := pulseSignal_integral (inlet_smooth c) (inlet_pos c) (hB p) (hs p) t hy
    have ev : inletCurl c y = inlet c y := by
      unfold inletCurl GatePair.trace GatePair.second
      rw [standard]
      rfl
    have er : GatePair.cut y = inletThreshold y := by
      unfold GatePair.cut GatePair.ratio GatePair.second
      rw [standard]
      rfl
    rw [ev,er]
    apply mul_left_cancel₀ (inlet_pos c _ hy).ne'
    dsimp [B] at h
    linear_combination h

/-- A single choice of physical controls for every positive compression
scale. Smoothness in the target parameter is joint with physical time. -/
def Scheduled (a : E →ᵃ[ℝ] (Plane → ℝ)) (S b : ℝ) (n : ℕ)
    (α : ℝ → ℝ → ℝ) (β : ℝ → E → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    (∀ p, IsSchedule Profiles.ρ (a p) S b δ n (α δ) (β δ p)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun q : E × ℝ => β δ q.1 q.2)

omit [FiniteDimensional ℝ E] in
theorem InflowProgram.schedule {S : ℝ} {s : TestSpace Ω} {R : E →L[ℝ] TestSpace Ω}
    {a : E →ᵃ[ℝ] (Plane → ℝ)} (hp : InflowProgram flow S s R a)
    (hS : 0 < S) (b : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ α β, Scheduled a S b n α β := by
  have h (δ : ℝ) (hd : 0 < δ) :=
    schedule_smooth_family Profiles.ρ_smooth Profiles.ρ_support.subset Profiles.ρ_mass
      hp.smooth hp.support hp.joint hS hd hn b
  choose! α β hα using h
  exact ⟨α, β, hα⟩

end LocalizedBoundary
