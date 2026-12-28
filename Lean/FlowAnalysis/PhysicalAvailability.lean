module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.QuadraticAvailability
public import FlowAnalysis.FiniteActuators

@[expose] public section

/-!
# Quadratic availability for the actual physical Sobolev profiles

The spatial operator in this module is the genuine projected convection of
smooth periodic real fields. No bilinear map defined on every element of one
fixed Sobolev space is introduced. The shifted-free limit, a reachability
relation, and its free-evolution compatibility are explicit hypotheses.

Under precisely those hypotheses, the proved actual stationarity
of the three large profiles yields availability of the three mixed profiles.
Consequently all ten directions of the extended actuator span are available
if the fixed seven are available. This is a physical assembly theorem,
with explicit pulse-limit and evolution hypotheses.
-/

noncomputable section

namespace FlowAnalysis.PhysicalAvailability

open Filter Set
open scoped Topology
open TorusSobolev Periodization CoreTransportSobolev MixedLinearity
open PhysicalQuadratic QuadraticAvailability LargePeriodicStationarity FiniteActuators

abbrev Plane := ℝ × ℝ

/-- The concrete analytic limit required by quadratic extension. The shift
and its diagonal are independently defined physical fields. -/
def HasPhysicalShiftedLimit (m : ℕ) (S : Reachability (Sobolev (m : ℝ)))
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ)) : Prop :=
  ∀ v ∈ S.smooth, ∀ ζ : Plane → Plane,
    ∀ hζ : ContDiff ℝ (⊤ : ℕ∞) ζ,
    ∀ hζp : ∀ p n, ζ (p + shift 1 n) = ζ p,
    S.Available (planarSobolev m ζ hζ hζp) →
      Tendsto (fun δ : ℝ => quadraticWord Φ δ (planarSobolev m ζ hζ hζp) v)
        (𝓝[>] 0) (𝓝 (v - selfConvection m ζ hζ hζp))

/-- One actual negative quadratic diagonal can be approximated in arbitrarily
small positive time once its actual shifted-free limit has been established. -/
theorem approximates_physical_negative_diagonal (m : ℕ)
    (S : Reachability (Sobolev (m : ℝ)))
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (free_continuous : ∀ δ : ℝ, 0 < δ → Continuous (Φ δ))
    (ζ : Plane → Plane) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    {v : Sobolev (m : ℝ)} (hv : v ∈ S.smooth)
    (havailable : S.Available (planarSobolev m ζ hζ hζp))
    (hlimit : Tendsto
      (fun δ : ℝ => quadraticWord Φ δ (planarSobolev m ζ hζ hζp) v)
      (𝓝[>] 0) (𝓝 (v - selfConvection m ζ hζ hζp)))
    (ε : ℝ) (hε : 0 < ε) (τ : ℝ) (hτ : 0 < τ) :
    ∃ t, 0 < t ∧ t < τ ∧ ∃ y, S.reaches t v y ∧
      ‖y - (v - selfConvection m ζ hζ hζp)‖ < ε := by
  have hpositive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have htime : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have himplements : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      S.Implements (quadraticWord Φ δ (planarSobolev m ζ hζ hζp)) δ := by
    filter_upwards [hpositive] with δ hδ
    exact implements_quadratic_word S Φ free_reaches δ hδ (free_continuous δ hδ) havailable
  exact approximates_limit_in_small_time S htime hpositive himplements hv hlimit ε hε τ hτ

/-- Stationarity supplies both signs for the genuine physical mixed term. -/
theorem available_physical_mixed (m : ℕ) (S : Reachability (Sobolev (m : ℝ)))
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (free_continuous : ∀ δ : ℝ, 0 < δ → Continuous (Φ δ))
    (hlimit : HasPhysicalShiftedLimit m S Φ)
    (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (havailable_u : S.Available (planarSobolev m u hu hup))
    (havailable_v : S.Available (planarSobolev m v hv hvp))
    (hstationary_u : selfConvection m u hu hup = 0)
    (hstationary_v : selfConvection m v hv hvp = 0) :
    S.Available (projectedMixed m u v hu hv hup hvp) := by
  intro x hx c ε hε τ hτ
  obtain ⟨a, b, hab⟩ := PhysicalQuadratic.signed_mixed_representation
    m u v hu hv hup hvp hstationary_u hstationary_v c
  let ζ : Plane → Plane := fun p => a • u p + b • v p
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ :=
    (contDiff_const.fun_smul hu).add (contDiff_const.fun_smul hv)
  have hζp : ∀ p n, ζ (p + shift 1 n) = ζ p := fun p n =>
    congrArg₂ (· + ·) (congrArg (fun w : Plane => a • w) (hup p n))
      (congrArg (fun w : Plane => b • w) (hvp p n))
  have hζeq : planarSobolev m ζ hζ hζp =
      a • planarSobolev m u hu hup + b • planarSobolev m v hv hvp := by
    unfold ζ
    rw [planarSobolev_add m (fun p => a • u p) (fun p => b • v p)
      (contDiff_const.fun_smul hu) (contDiff_const.fun_smul hv)
      (fun p n => congrArg (fun w : Plane => a • w) (hup p n))
      (fun p n => congrArg (fun w : Plane => b • w) (hvp p n)),
      planarSobolev_smul m u hu hup a, planarSobolev_smul m v hv hvp b]
  have hζavailable : S.Available (planarSobolev m ζ hζ hζp) := by
    rw [hζeq]
    exact S.available_add (S.available_smul havailable_u a) (S.available_smul havailable_v b)
  have htarget : x - selfConvection m ζ hζ hζp =
      x + c • projectedMixed m u v hu hv hup hvp := by
    rw [sub_eq_add_neg, hab]
  simpa only [htarget] using
    approximates_physical_negative_diagonal m S Φ free_reaches free_continuous
      ζ hζ hζp hx hζavailable (hlimit x hx ζ hζ hζp hζavailable) ε hε τ hτ

/-- The actual large profiles satisfy the stationarity premise of the
physical availability theorem, by the proved pressure identity. -/
theorem large_selfConvection_eq_zero (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (c : Plane) :
    selfConvection m (periodicLarge a c) (periodicLarge_contDiff ha c)
      (periodicLarge_periodic a c) = 0 :=
  projected_largeSelfTransport_eq_zero m ha hsmall c

theorem available_large_mixed (m : ℕ) (S : Reachability (Sobolev (m : ℝ)))
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (free_continuous : ∀ δ : ℝ, 0 < δ → Continuous (Φ δ))
    (hlimit : HasPhysicalShiftedLimit m S Φ)
    {a : ℝ} (ha : 0 < a) (hsmall : 10 * a < 1) (c d : Plane)
    (hc : S.Available (largeSobolev m ha c))
    (hd : S.Available (largeSobolev m ha d)) :
    S.Available (mixedProfile m ha c d) :=
  available_physical_mixed m S Φ free_reaches free_continuous hlimit
    (periodicLarge a c) (periodicLarge a d) (periodicLarge_contDiff ha c)
    (periodicLarge_contDiff ha d) (periodicLarge_periodic a c) (periodicLarge_periodic a d)
    hc hd (large_selfConvection_eq_zero m ha hsmall c)
    (large_selfConvection_eq_zero m ha hsmall d)

/-- All ten actual extended profiles are available once the fixed seven
are available and the concrete shifted-free limit is supplied. -/
theorem available_extendedProfile (m : ℕ) (S : Reachability (Sobolev (m : ℝ)))
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (free_continuous : ∀ δ : ℝ, 0 < δ → Continuous (Φ δ))
    (hlimit : HasPhysicalShiftedLimit m S Φ)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (hprofiles : ∀ i : Fin 7, S.Available (profile m ha hR i)) (i : Fin 10) :
    S.Available (extendedProfile m ha hR i) := by
  fin_cases i
  · exact hprofiles 0
  · exact hprofiles 1
  · exact hprofiles 2
  · exact hprofiles 3
  · exact hprofiles 4
  · exact hprofiles 5
  · exact hprofiles 6
  · exact available_large_mixed m S Φ free_reaches free_continuous hlimit ha hsmall
      0 (a, 0) (hprofiles 0) (hprofiles 1)
  · exact available_large_mixed m S Φ free_reaches free_continuous hlimit ha hsmall
      0 (0, a) (hprofiles 0) (hprofiles 2)
  · exact available_large_mixed m S Φ free_reaches free_continuous hlimit ha hsmall
      (a, 0) (0, a) (hprofiles 1) (hprofiles 2)

/-- Availability of the whole actual extended span, with no extra virtual
directions postulated in the reachability structure. -/
theorem extendedSpace_le_available (m : ℕ) (S : Reachability (Sobolev (m : ℝ)))
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (free_reaches : ∀ δ : ℝ, 0 < δ → ∀ v ∈ S.smooth, S.reaches δ v (Φ δ v))
    (free_continuous : ∀ δ : ℝ, 0 < δ → Continuous (Φ δ))
    (hlimit : HasPhysicalShiftedLimit m S Φ)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (hprofiles : ∀ i : Fin 7, S.Available (profile m ha hR i)) :
    extendedSpace m ha hR ≤ S.availableSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact available_extendedProfile m S Φ free_reaches free_continuous hlimit
    ha hR hsmall hprofiles i

end FlowAnalysis.PhysicalAvailability
