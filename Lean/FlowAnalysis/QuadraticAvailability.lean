module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Algebra
public import FlowAnalysis.Availability

@[expose] public section

/-!
# Quadratic extension from a shifted free evolution

Choose the translation amplitude and the positive duration of a finite
word first. The assumed limit of its ideal endpoints then gives control
in arbitrarily short positive time. For stationary fields, polarization
produces both signs of the mixed interaction. The reachability relation
and evolution are abstract, and the bilinear map is algebraic.
-/

noncomputable section

namespace FlowAnalysis.QuadraticAvailability

open Filter Set
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An implemented family with positive nominal times tending to zero and
an actual endpoint limit yields arbitrarily small positive-time reachable
approximations to that limit. The parameter is chosen before invoking the
implementation with its error and overhead tolerances. -/
theorem approximates_limit_in_small_time (S : Reachability V)
    {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → V → V} {a : ι → ℝ}
    (htime : Tendsto a l (𝓝 0))
    (hpositive : ∀ᶠ i in l, 0 < a i)
    (himplements : ∀ᶠ i in l, S.Implements (F i) (a i))
    {v w : V} (hv : v ∈ S.smooth)
    (hlimit : Tendsto (fun i => F i v) l (𝓝 w))
    (ε : ℝ) (hε : 0 < ε) (τ : ℝ) (hτ : 0 < τ) :
    ∃ t, 0 < t ∧ t < τ ∧ ∃ y, S.reaches t v y ∧ ‖y - w‖ < ε := by
  have htimeSmall : ∀ᶠ i in l, a i < τ / 2 :=
    htime.eventually (Iio_mem_nhds (by positivity))
  have hendpoint : ∀ᶠ i in l, dist (F i v) w < ε / 2 :=
    hlimit.eventually (Metric.ball_mem_nhds w (by positivity))
  obtain ⟨i, hiPositive, hiTime, hiEndpoint, hiImplements⟩ :=
    (hpositive.and (htimeSmall.and (hendpoint.and himplements))).exists
  obtain ⟨t, hat, ht, y, hry, hey⟩ :=
    hiImplements v hv (ε / 2) (by positivity) (τ / 2) (by positivity)
  refine ⟨t, hiPositive.trans_le hat, by linarith, y, hry, ?_⟩
  have he : ‖F i v - w‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hiEndpoint
  calc
    ‖y - w‖ ≤ ‖y - F i v‖ + ‖F i v - w‖ := by
      simpa only [dist_eq_norm] using dist_triangle y (F i v) w
    _ < ε := by linarith

/-- A signed family of implemented endpoint maps with nominal time tending
to zero gives availability of its limiting increment. No desired increment
is assumed available in this statement. -/
theorem available_of_implemented_small_time_limits (S : Reachability V)
    {ι : Type*} {l : Filter ι} [NeBot l]
    {h : V} {F : ℝ → ι → V → V} {a : ι → ℝ}
    (htime : Tendsto a l (𝓝 0))
    (hpositive : ∀ᶠ i in l, 0 < a i)
    (himplements : ∀ c : ℝ, ∀ᶠ i in l, S.Implements (F c i) (a i))
    (hlimit : ∀ v ∈ S.smooth, ∀ c : ℝ,
      Tendsto (fun i => F c i v) l (𝓝 (v + c • h))) :
    S.Available h := by
  intro v hv c ε hε τ hτ
  exact approximates_limit_in_small_time S htime hpositive (himplements c)
    hv (hlimit v hv c) ε hε τ hτ

/-- An exact free evolution over a fixed positive duration implements its
endpoint map with zero additional error and zero time overhead. -/
theorem implements_free (S : Reachability V) (Φ : ℝ → V → V)
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (δ : ℝ) (hδ : 0 < δ) : S.Implements (Φ δ) δ := by
  intro v hv ε hε τ hτ
  refine ⟨δ, le_rfl, by linarith, Φ δ v, free_reaches δ hδ v hv, ?_⟩
  simpa only [sub_self, norm_zero] using hε

/-- Translation by a fixed vector, a fixed free interval, then translation
back. The translation amplitude has already been fixed in this definition. -/
def shiftedFree (Φ : ℝ → V → V) (δ : ℝ) (z : V) : V → V :=
  fun v => Φ δ (v + z) - z

omit [NormedSpace ℝ V] in
theorem continuous_shiftedFree (Φ : ℝ → V → V) (δ : ℝ) (z : V)
    (hΦ : Continuous (Φ δ)) : Continuous (shiftedFree Φ δ z) :=
  (hΦ.comp (continuous_id.add continuous_const)).sub continuous_const

/-- The three-operation word is implementable for a fixed positive free
duration. Continuity is required only for that fixed free endpoint map;
no uniform estimate over unbounded translation amplitudes is assumed. -/
theorem implements_shifted_free (S : Reachability V) (Φ : ℝ → V → V)
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (δ : ℝ) (hδ : 0 < δ) (hΦ : Continuous (Φ δ))
    {z : V} (hz : S.Available z) :
    S.Implements (shiftedFree Φ δ z) δ := by
  have hp := S.implements_translation hz
  have hf := implements_free S Φ free_reaches δ hδ
  have hm := S.implements_translation (S.available_smul hz (-1))
  have hfirst := S.implements_comp hp hf hΦ
  have hlast := S.implements_comp hfirst hm
    (continuous_id.add continuous_const)
  change S.Implements (fun v => Φ δ (v + z) - z) δ
  simpa only [Function.comp_def, zero_add, add_zero, neg_one_smul,
    sub_eq_add_neg] using hlast

/-- The actual scaling in this construction's shifted-free word. The square-root
reciprocal is a fixed scalar whenever this word is implemented. -/
def quadraticWord (Φ : ℝ → V → V) (δ : ℝ) (ζ : V) : V → V :=
  shiftedFree Φ δ ((Real.sqrt δ)⁻¹ • ζ)

theorem quadraticWord_apply (Φ : ℝ → V → V) (δ : ℝ) (ζ v : V) :
    quadraticWord Φ δ ζ v =
      Φ δ (v + (Real.sqrt δ)⁻¹ • ζ) - (Real.sqrt δ)⁻¹ • ζ := rfl

/-- Availability of the base translation gives implementation of its entire
quadratic word at each fixed positive nominal time. -/
theorem implements_quadratic_word (S : Reachability V) (Φ : ℝ → V → V)
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (δ : ℝ) (hδ : 0 < δ) (hΦ : Continuous (Φ δ))
    {ζ : V} (hζ : S.Available ζ) :
    S.Implements (quadraticWord Φ δ ζ) δ :=
  implements_shifted_free S Φ free_reaches δ hδ hΦ
    (S.available_smul hζ ((Real.sqrt δ)⁻¹))

/-- A shifted-free limit gives one signed quadratic endpoint increment.
This is deliberately not a claim of bidirectional availability of a general
quadratic diagonal. Stationarity is used later to obtain both signs. -/
theorem approximates_negative_diagonal_of_shifted_free_limit
    (S : Reachability V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (Φ : ℝ → V → V)
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (free_continuous : ∀ δ : ℝ, 0 < δ → Continuous (Φ δ))
    {v ζ : V} (hv : v ∈ S.smooth) (hζ : S.Available ζ)
    (hlimit : Tendsto
      (fun δ : ℝ => Φ δ (v + (Real.sqrt δ)⁻¹ • ζ) - (Real.sqrt δ)⁻¹ • ζ)
      (𝓝[>] 0) (𝓝 (v - Algebra.diagonal B ζ)))
    (ε : ℝ) (hε : 0 < ε) (τ : ℝ) (hτ : 0 < τ) :
    ∃ t, 0 < t ∧ t < τ ∧ ∃ y,
      S.reaches t v y ∧ ‖y - (v - Algebra.diagonal B ζ)‖ < ε := by
  have hpositive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have htime : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have himplements : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      S.Implements (quadraticWord Φ δ ζ) δ := by
    filter_upwards [hpositive] with δ hδ
    exact implements_quadratic_word S Φ free_reaches δ hδ (free_continuous δ hδ) hζ
  exact approximates_limit_in_small_time S htime hpositive himplements hv
    hlimit ε hε τ hτ

/-- The bidirectional quadratic extension for stationary available vectors.

The shifted-free pulse limit is an explicit analytic hypothesis, restricted
here to smooth available shifts. The proof derives the desired mixed
availability; it does not assume it in a reachability or closure field.
The algebraic bilinear map is not asserted to be bounded on a PDE Sobolev
phase space. Constructing its actual PDE realization remains separate. -/
theorem available_mixed_of_shifted_free_limit
    (S : Reachability V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (Φ : ℝ → V → V)
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (free_continuous : ∀ δ : ℝ, 0 < δ → Continuous (Φ δ))
    (shifted_limit : ∀ v ∈ S.smooth, ∀ ζ ∈ S.smooth, S.Available ζ →
      Tendsto
        (fun δ : ℝ => Φ δ (v + (Real.sqrt δ)⁻¹ • ζ) - (Real.sqrt δ)⁻¹ • ζ)
        (𝓝[>] 0) (𝓝 (v - Algebra.diagonal B ζ)))
    {h k : V} (hhSmooth : h ∈ S.smooth) (hkSmooth : k ∈ S.smooth)
    (hhAvailable : S.Available h) (hkAvailable : S.Available k)
    (hhStationary : Algebra.diagonal B h = 0)
    (hkStationary : Algebra.diagonal B k = 0) :
    S.Available (Algebra.mixed B h k) := by
  intro v hv c ε hε τ hτ
  obtain ⟨a, b, hab⟩ :=
    Algebra.signed_mixed_representation B h k hhStationary hkStationary c
  have hζSmooth : a • h + b • k ∈ S.smooth :=
    S.smooth.add_mem (S.smooth.smul_mem a hhSmooth) (S.smooth.smul_mem b hkSmooth)
  have hζAvailable : S.Available (a • h + b • k) :=
    S.available_add (S.available_smul hhAvailable a) (S.available_smul hkAvailable b)
  have htarget : v - Algebra.diagonal B (a • h + b • k) =
      v + c • Algebra.mixed B h k := by
    rw [sub_eq_add_neg, hab]
  simpa only [htarget] using
    approximates_negative_diagonal_of_shifted_free_limit S B Φ free_reaches
      free_continuous hv hζAvailable (shifted_limit v hv _ hζSmooth hζAvailable)
      ε hε τ hτ

/-- Convenient specialization when the shifted-free limit is supplied for
all smooth shifts, as stated in this construction's quadratic-pulse lemma. -/
theorem available_mixed_of_all_smooth_shifted_free_limit
    (S : Reachability V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (Φ : ℝ → V → V)
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (free_continuous : ∀ δ : ℝ, 0 < δ → Continuous (Φ δ))
    (shifted_limit : ∀ v ∈ S.smooth, ∀ ζ ∈ S.smooth,
      Tendsto
        (fun δ : ℝ => Φ δ (v + (Real.sqrt δ)⁻¹ • ζ) - (Real.sqrt δ)⁻¹ • ζ)
        (𝓝[>] 0) (𝓝 (v - Algebra.diagonal B ζ)))
    {h k : V} (hhSmooth : h ∈ S.smooth) (hkSmooth : k ∈ S.smooth)
    (hhAvailable : S.Available h) (hkAvailable : S.Available k)
    (hhStationary : Algebra.diagonal B h = 0)
    (hkStationary : Algebra.diagonal B k = 0) :
    S.Available (Algebra.mixed B h k) :=
  available_mixed_of_shifted_free_limit S B Φ free_reaches free_continuous
    (fun v hv ζ hζ _ => shifted_limit v hv ζ hζ)
    hhSmooth hkSmooth hhAvailable hkAvailable hhStationary hkStationary

end FlowAnalysis.QuadraticAvailability
