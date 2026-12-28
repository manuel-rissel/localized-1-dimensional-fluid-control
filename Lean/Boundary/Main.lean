module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Statement
public import Boundary.Pairing
public import Boundary.Comparison
public import Boundary.Lift

/-!
# Conditional control by a pair of boundary profiles

This is a reduction to explicitly stated analytic hypotheses. Neither the
existence of a smooth non-stagnating steady flow nor the estimates for the
transported and viscous solutions are postulated as Lean axioms.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Metric Filter MeasureTheory Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The analytic facts used in the Dirichlet reconstruction. -/
structure Elliptic (Ω : Set Plane) : Prop where
  gradients : ∀ u : X Ω, curl Ω u = 0 → GradientLimit Ω (val Ω u)
  poisson : DirichletPoisson Ω
  rellich : IsCompactOperator (val Ω)

omit spatialPair in
theorem Elliptic.bijective (ell : Elliptic Ω) (ho : IsOpen Ω) : Function.Bijective (curl Ω) :=
  curl_bijective ho ell.gradients ell.poisson

/-- The controlled part of a trajectory through time T-τ. -/
def Before (c : Chart Ω Γ) (ν T Δ : ℝ) (u₀ : H Ω) (F : ℝ → H Ω) (τ : ℝ) : Set (H Ω) :=
  {y | ∃ α β : ℝ → ℝ, Control T Δ α ∧ Control T Δ β ∧
    tsupport α ⊆ Iic (T-τ) ∧ tsupport β ⊆ Iic (T-τ) ∧
    Endpoint c ν (T-τ) u₀ F α β y}

/-- Positive-time smoothing, continuity at the terminal end of a
shrinking interval, and continuation with unchanged coefficients.
The values of free on the complement of the tangent space can be
defined by composing with the orthogonal projection onto that space. -/
structure Continuation (c : Chart Ω Γ) (ν T Δ : ℝ) (u₀ : H Ω) (F : ℝ → H Ω)
    (free : ℝ → H Ω → X Ω) : Prop where
  continuous : ∀ τ ∈ Ioo 0 Δ, Continuous (free τ)
  short : ∀ x : X Ω, ContinuousAt
    (fun p : ℝ × X Ω => if p.1 ≤ 0 then p.2 else free p.1 (val Ω p.2)) (0, x)
  extend : ∀ τ ∈ Ioo 0 Δ, ∀ α β, Control T Δ α → Control T Δ β →
    tsupport α ⊆ Iic (T-τ) → tsupport β ⊆ Iic (T-τ) →
    ∀ y, Endpoint c ν (T-τ) u₀ F α β y →
      Endpoint c ν T u₀ F α β (val Ω (free τ y))

variable {c : Chart Ω Γ} {ν T Δ : ℝ} {u₀ : H Ω} {F : ℝ → H Ω}

theorem Continuation.freeEvolution {free : ℝ → H Ω → X Ω}
    (hf : Continuation c ν T Δ u₀ F free) :
    FreeEvolution (val Ω) Δ (Before c ν T Δ u₀ F) (Reachable c ν T Δ u₀ F) free := by
  refine ⟨hf.continuous, hf.short, ?_⟩
  rintro τ hτ y ⟨α,β,ha,hb,hα,hβ,he⟩
  exact ⟨α, β, ha, hb, hf.extend τ hτ α β ha hb hα hβ y he⟩

/-- For one fixed cycle count, these are a solvability assertion and
the local estimates for the prescribed controls. The response is only
required for sufficiently small positive compression scales. -/
def ViscousEstimates (c : Chart Ω Γ) (ν b S : ℝ) (u₀ : H Ω) (F : ℝ → H Ω)
    (K : Vorticity Ω →L[ℝ] X Ω) (a : E →ᵃ[ℝ] (Plane → ℝ)) (r : ℝ)
    (Y : ℕ → E →ᵃ[ℝ] Vorticity Ω) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (α : ℝ → ℝ → ℝ) (β : ℝ → E → ℝ → ℝ), Scheduled a S b n α β →
    ∃ U : ℝ → C(closedBall (0 : E) r, H Ω),
      (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p : closedBall (0 : E) r, Endpoint c ν b u₀ F (α δ) (β δ p) (U δ p)) ∧
      ∀ p : ℝ → closedBall (0 : E) r, TubeBounds Ω ν b S F
        (fun δ => ‖U δ (p δ) - val Ω (K (Y n (p δ)))‖)

/-- The unresolved transport and parabolic estimates refer to the same
sequence Y. The force and viscosity are fixed throughout. -/
def EvolutionEstimates (flow : SteadyFlow c) (ν T Δ : ℝ) (u₀ : H Ω) (F : ℝ → H Ω)
    (K : Vorticity Ω →L[ℝ] X Ω) (P : X Ω →L[ℝ] E) : Prop :=
  (∃ free, Continuation c ν T Δ u₀ F free) ∧
  ∀ b ∈ Ioo (T-Δ) T, ∀ (s : TestSpace Ω) (R : P.range →L[ℝ] TestSpace Ω) (r : ℝ),
    0 < r → ∀ S : ℝ, 0 < S → ∀ a, InflowProgram flow S s R a →
      ∃ Y : ℕ → P.range →ᵃ[ℝ] Vorticity Ω,
        ParticleEstimates flow S a Y ∧ ViscousEstimates c ν b S u₀ F K a r Y

theorem scheduled_before {τ S : ℝ} (hτ : τ ∈ Ioo 0 Δ)
    {a : E →ᵃ[ℝ] (Plane → ℝ)} {n : ℕ} {α : ℝ → ℝ → ℝ} {β : ℝ → E → ℝ → ℝ}
    (hs : Scheduled a S (T-τ) n α β) {r : ℝ} {U : ℝ → C(closedBall (0 : E) r, H Ω)}
    (hu : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p : closedBall (0 : E) r, Endpoint c ν (T-τ) u₀ F (α δ) (β δ p) (U δ p)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p, U δ p ∈ Before c ν T Δ u₀ F τ := by
  have ht : Tendsto (fun δ : ℝ => T-τ-δ*S) (𝓝[>] 0) (𝓝 (T-τ)) := by
    have hh : Continuous (fun δ : ℝ => T-τ-δ*S) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    simpa only [zero_mul, sub_zero] using
      (hh.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have hleft : T-Δ < T-τ := sub_lt_sub_left hτ.2 T
  filter_upwards [hu, self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hleft)] with δ h hδ hl
  intro p
  have sched := (hs δ hδ).1 p
  obtain ⟨ha,hb⟩ := sched.window hl (sub_lt_self T hτ.1)
  exact ⟨α δ, β δ p, ⟨sched.smooth_left,sched.compact_left,ha⟩,
    ⟨sched.smooth_right,sched.compact_right,hb⟩,
    sched.support_left.trans Icc_subset_Iic_self,
    sched.support_right.trans Icc_subset_Iic_self, h p⟩

/-- Use the controls given by the primitive on the time interval
ending at b. The support condition is automatic for small scales. -/
theorem cycles_from_estimates [FiniteDimensional ℝ E] (standard : GatePair.extra = none)
    (dom : Domain Ω Γ) (flow : SteadyFlow c)
    (K : Vorticity Ω →L[ℝ] X Ω) {τ : ℝ} (hτ : τ ∈ Ioo 0 Δ)
    (s : TestSpace Ω) (R : E →L[ℝ] TestSpace Ω) (r : ℝ)
    (est : ∀ S : ℝ, 0 < S → ∀ a, InflowProgram flow S s R a →
      ∃ Y : ℕ → E →ᵃ[ℝ] Vorticity Ω,
        ParticleEstimates flow S a Y ∧ ViscousEstimates c ν (T-τ) S u₀ F K a r Y) :
    ∃ S : ℝ, 0 < S ∧ ∃ Y : ℕ → E →ᵃ[ℝ] Vorticity Ω,
      TransportBounds S Y (regularFamily (TestSpace Ω) s R) ∧
      ∀ n : ℕ, 0 < n → ∃ U : ℝ → C(closedBall (0 : E) r, H Ω),
        (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p, U δ p ∈ Before c ν T Δ u₀ F τ) ∧
        ∀ p : ℝ → closedBall (0 : E) r,
          CompressionBounds ν (T-τ) S F (fun δ => ‖U δ (p δ) - val Ω (K (Y n (p δ)))‖) := by
  have hk := dom.bounded.isCompact_closure
  obtain ⟨S,hS,a,hp⟩ := program_exists flow standard dom.isOpen hk dom.nonempty s R
  obtain ⟨Y,hy,hv⟩ := est S hS a hp
  refine ⟨S, hS, Y, hy.transport dom.isOpen hk dom.nonempty hS hp, ?_⟩
  intro n hn
  obtain ⟨α,β,hs⟩ := hp.schedule flow hS (T-τ) hn
  obtain ⟨U,hu,hb⟩ := hv n hn α β hs
  exact ⟨U, scheduled_before hτ hs hu, fun p => (hb p).compression hk hS.le⟩


set_option maxHeartbeats 600000 in
/-- Reduction at one viscosity and for one prescribed external force. -/
theorem target_of_estimates [FiniteDimensional ℝ E] (standard : GatePair.extra = none)
    (dom : Domain Ω Γ) (ell : Elliptic Ω) (flow : SteadyFlow c)
    (hΔ : 0 < Δ) (hT : Δ < T) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (P : X Ω →L[ℝ] E)
    (he : EvolutionEstimates flow ν T Δ u₀ F
      (reconstruction (ell.bijective dom.isOpen)).toContinuousLinearMap P) :
    Target c ν T Δ u₀ F P := by
  obtain ⟨⟨free,hf⟩, estimates⟩ := he
  have hc := ell.bijective dom.isOpen
  have hd := dense_reconstruction hc (TestSpace Ω) (testSpace_dense dom.isOpen)
  intro v ε hε
  refine endpoint_reduction (ν := ν) hΔ hT hF (val Ω) (TestSpace Ω)
    (reconstruction hc).toContinuousLinearMap hd (Spatial.compact_reconstruction hc ell.rellich)
    P _ _ free hf.freeEvolution ?_ v ε hε
  intro τ hτ s R r hr
  exact cycles_from_estimates (E := P.range) standard dom flow (reconstruction hc).toContinuousLinearMap
    hτ s R r (estimates (T-τ) ⟨sub_lt_sub_left hτ.2 T, sub_lt_self T hτ.1⟩ s R r hr)

/-- Analytic obligations left by the reduction, separated from the
unconditional goal so that the gap is visible in the theorem type. -/
def AnalyticInputs : Prop :=
  ∀ Ω Γ : Set Plane, ∀ dom : Domain Ω Γ,
    ∃ (c : Chart Ω Γ) (ell : Elliptic Ω) (flow : SteadyFlow c), c.Uniform ∧
      ∀ ν T : ℝ, 0 < ν → 0 < T →
      ∀ u₀ ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
      ∀ Δ : ℝ, 0 < Δ → Δ < T →
      ∀ k : ℕ, ∀ P : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k),
        EvolutionEstimates flow ν T Δ u₀ F
          (reconstruction (ell.bijective dom.isOpen)).toContinuousLinearMap P

/-- First reduction for paired boundary control.
The next reduction is in Boundary.Advance. -/
theorem paired_boundary_control_of_analyticInputs (standard : GatePair.extra = none) (h : AnalyticInputs) : PairedBoundaryControl := by
  intro Ω Γ dom
  obtain ⟨c,ell,flow,hu,he⟩ := h Ω Γ dom
  refine ⟨c, hu, ?_⟩
  intro ν T hν hT u₀ hu F hF Δ hΔ hd k P
  exact target_of_estimates standard dom ell flow hΔ hd hF P (he ν T hν hT u₀ hu F hF Δ hΔ hd k P)

end LocalizedBoundary
