module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearizedProjectionEvolution
public import FlowAnalysis.LinearizedProjectionBounds
public import FlowAnalysis.ReturnMeanConnection
public import FlowAnalysis.ReturnMeanTimeSupport
public import FlowAnalysis.ReturnCharacteristicBackground

@[expose] public section

/-!
# A constructed solenoidal mean-preserving localized linear connection

The background, characteristic formula, positive denominator, mean bump,
canonical Poisson potential and final force are one construction.
Only the nonempty open control region and smooth periodic solenoidal
endpoint fields are selected.  Equality of their actual physical means is
needed for the terminal endpoint.  The force is smooth, has zero mean,
and has a common compact spatial support in the control region and a
common compact temporal support inside (0,1), independent of endpoints.

This is a linear connection about one constructed return background. It
does not assert that all endpoint-dependent forces lie in a fixed finite
dimensional actuator space, or prove nonlinear Navier--Stokes reachability.
-/

noncomputable section

namespace FlowAnalysis.ConstructedLinearConnection

open Set Periodization LocalTorusForcing TorusFourier FourierLeray TorusSobolev
open TorusSmooth SobolevLens CoreTransportSobolev PhysicalStress
open GlobalBackgroundEvolution GlobalVectorCalculus PhysicalMean
open CanonicalLinearizedProjection LinearizedProjectionEvolution

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

structure Geometry (ω : Set Torus) where
  schedule : ReturnCharacteristicData.Data ω
  bump : NormalizedLocalizedBump.Data ω

theorem nonempty_geometry (hω : IsOpen ω) (hne : ω.Nonempty) : Nonempty (Geometry ω) :=
  ⟨⟨ReturnCharacteristicData.of_open hω hne, NormalizedLocalizedBump.ofOpen hω hne⟩⟩

def geometryOfOpen (hω : IsOpen ω) (hne : ω.Nonempty) : Geometry ω :=
  Classical.choice (nonempty_geometry hω hne)

/-- The endpoint assumptions are precisely smooth periodic solenoidal data. -/
structure Endpoint where
  value : Plane → Plane
  smooth : ContDiff ℝ (⊤ : ℕ∞) value
  periodic : ∀ x n, value (x + shift 1 n) = value x
  solenoidal : ∀ x, divergence value x = 0

def endpointSobolev (v : Endpoint) (m : ℕ) : Sobolev (m : ℝ) :=
  planarSobolev m v.value v.smooth v.periodic

def background (d : Geometry ω) : Family where
  value := ReturnCharacteristicData.U d.schedule
  smooth := ReturnCharacteristicData.U_contDiff d.schedule
  periodic := ReturnCharacteristicData.U_periodic d.schedule

def rawState (d : Geometry ω) (v₀ v₁ : Endpoint) : Family where
  value := ReturnMeanConnection.path d.schedule d.bump v₀.value v₁.value
  smooth := ReturnMeanConnection.path_contDiff _ _ _ _ v₀.smooth v₁.smooth
  periodic := ReturnMeanConnection.path_periodic _ _ _ _ v₀.periodic v₁.periodic

def rawForce (d : Geometry ω) (v₀ v₁ : Endpoint) : Family where
  value := ReturnMeanConnection.control d.schedule d.bump v₀.value v₁.value
  smooth := ReturnMeanConnection.control_contDiff _ _ _ _ v₀.smooth v₁.smooth
  periodic := ReturnMeanConnection.control_periodic _ _ _ _ v₀.periodic v₁.periodic

def connectedState (d : Geometry ω) (v₀ v₁ : Endpoint) : Family :=
  stateFamily (rawState d v₀ v₁)

def localizedForce (d : Geometry ω) (v₀ v₁ : Endpoint) : Family :=
  forceFamily (background d) (rawState d v₀ v₁) (rawForce d v₀ v₁)

/-- The usual pressure, appearing with a plus gradient on the left. -/
def standardPressure (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) (x : Plane) : ℝ :=
  -CanonicalLinearizedProjection.pressure (background d) (rawState d v₀ v₁) t x

theorem background_divergence (d : Geometry ω) (t : ℝ) (x : Plane) :
    divergence ((background d).value t) x = 0 :=
  ReturnCharacteristicData.U_divergence d.schedule t x

theorem background_mean_zero (d : Geometry ω) (m : ℕ) (t : ℝ) :
    mean (realization (background d) m t).1 = 0 :=
  ReturnCharacteristicBackground.U_mean_zero d.schedule m t

theorem raw_equation (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) (x : Plane) :
    timeDerivative (rawState d v₀ v₁).value t x +
      transport ((background d).value t) ((rawState d v₀ v₁).value t) x +
      transport ((rawState d v₀ v₁).value t) ((background d).value t) x =
        (rawForce d v₀ v₁).value t x := by
  rw [timeDerivative_eq_deriv _ (rawState d v₀ v₁).smooth]
  exact ReturnMeanConnection.path_equation _ _ _ _ v₀.smooth v₁.smooth t x

theorem connectedState_initial (d : Geometry ω) (v₀ v₁ : Endpoint) :
    (connectedState d v₀ v₁).value 0 = v₀.value := by
  have he : (rawState d v₀ v₁).value 0 = v₀.value :=
    ReturnMeanConnection.path_initial _ _ _ _
  have hd : ∀ x, divergence ((rawState d v₀ v₁).value 0) x = 0 := by
    rw [he]
    exact v₀.solenoidal
  exact (state_eq_of_divergence_zero _ 0 hd).trans he

theorem connectedState_final (d : Geometry ω) (v₀ v₁ : Endpoint)
    (hm : physicalMean v₁.value = physicalMean v₀.value) :
    (connectedState d v₀ v₁).value 1 = v₁.value := by
  have he : (rawState d v₀ v₁).value 1 = v₁.value :=
    ReturnMeanConnection.path_final _ _ _ _ hm
  have hd : ∀ x, divergence ((rawState d v₀ v₁).value 1) x = 0 := by
    rw [he]
    exact v₁.solenoidal
  exact (state_eq_of_divergence_zero _ 1 hd).trans he

theorem connectedState_divergence (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) (x : Plane) :
    divergence ((connectedState d v₀ v₁).value t) x = 0 :=
  state_divergence (rawState d v₀ v₁) t x

theorem rawState_mean (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ) (t : ℝ) :
    mean (realization (rawState d v₀ v₁) m t).1 = mean (endpointSobolev v₀ m).1 := by
  have hm := ReturnMeanConnection.path_mean d.schedule d.bump v₀.value v₁.value
    v₀.smooth v₁.smooth t
  apply PiLp.ext
  intro i
  fin_cases i
  · change mean (planarSobolev m ((rawState d v₀ v₁).value t) _ _).1 0 =
      mean (planarSobolev m v₀.value v₀.smooth v₀.periodic).1 0
    rw [fourierMean_first, fourierMean_first]
    exact congrArg (fun z : Plane => (z.1 : ℂ)) hm
  · change mean (planarSobolev m ((rawState d v₀ v₁).value t) _ _).1 1 =
      mean (planarSobolev m v₀.value v₀.smooth v₀.periodic).1 1
    rw [fourierMean_second, fourierMean_second]
    exact congrArg (fun z : Plane => (z.2 : ℂ)) hm

theorem connectedState_mean (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ) (t : ℝ) :
    mean (realization (connectedState d v₀ v₁) m t).1 = mean (endpointSobolev v₀ m).1 := by
  change mean (realization (stateFamily (rawState d v₀ v₁)) m t).1 = _
  rw [state_realization, projection_mean]
  exact rawState_mean d v₀ v₁ m t

theorem localizedForce_mean_zero (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ) (t : ℝ) :
    mean (realization (localizedForce d v₀ v₁) m t).1 = 0 :=
  force_mean_zero (background d) (rawState d v₀ v₁) (rawForce d v₀ v₁)
    (raw_equation d v₀ v₁) (background_divergence d) m _ (rawState_mean d v₀ v₁ m) t

theorem localizedForce_physicalMean_zero (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) :
    physicalMean ((localizedForce d v₀ v₁).value t) = 0 :=
  (physicalMean_zero_iff 0 _ ((localizedForce d v₀ v₁).slice_smooth t)
    ((localizedForce d v₀ v₁).periodic t)).mpr (localizedForce_mean_zero d v₀ v₁ 0 t)

theorem full_physical_equation (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) (x : Plane) :
    timeDerivative (connectedState d v₀ v₁).value t x +
      transport ((background d).value t) ((connectedState d v₀ v₁).value t) x +
      transport ((connectedState d v₀ v₁).value t) ((background d).value t) x =
        (localizedForce d v₀ v₁).value t x +
          PeriodicStationarity.planarGradient
            (CanonicalLinearizedProjection.pressure (background d) (rawState d v₀ v₁) t) x :=
  physical_equation _ _ _ (raw_equation d v₀ v₁) t x

theorem standard_pressure_equation (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) (x : Plane) :
    timeDerivative (connectedState d v₀ v₁).value t x +
      transport ((background d).value t) ((connectedState d v₀ v₁).value t) x +
      transport ((connectedState d v₀ v₁).value t) ((background d).value t) x +
      PeriodicStationarity.planarGradient (standardPressure d v₀ v₁ t) x =
        (localizedForce d v₀ v₁).value t x := by
  have hn : PeriodicStationarity.planarGradient (standardPressure d v₀ v₁ t) x =
      -PeriodicStationarity.planarGradient
        (CanonicalLinearizedProjection.pressure (background d) (rawState d v₀ v₁) t) x := by
    change PeriodicStationarity.planarGradient (fun y =>
      -CanonicalLinearizedProjection.pressure (background d) (rawState d v₀ v₁) t y) x = _
    ext <;> simp only [PeriodicStationarity.planarGradient,
      fderiv_fun_neg, neg_apply, Prod.fst_neg, Prod.snd_neg]
  rw [hn, full_physical_equation]
  abel

theorem standardPressure_joint_smooth (d : Geometry ω) (v₀ v₁ : Endpoint) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (standardPressure d v₀ v₁)) :=
  (CanonicalLinearizedProjection.pressure_joint_smooth (background d) (rawState d v₀ v₁)).neg

theorem hasDerivAt_full_projected_equation (d : Geometry ω) (v₀ v₁ : Endpoint)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (realization (connectedState d v₀ v₁) m)
      (projection (m : ℝ) (realization (localizedForce d v₀ v₁) m t) -
        projectedMixed m ((background d).value t) ((connectedState d v₀ v₁).value t)
          ((background d).slice_smooth t) ((connectedState d v₀ v₁).slice_smooth t)
          ((background d).periodic t) ((connectedState d v₀ v₁).periodic t)) t :=
  hasDerivAt_projected_equation _ _ _ (raw_equation d v₀ v₁) m t

def spatialRegion (d : Geometry ω) : Set Torus :=
  (tsupport d.schedule.χ ∪ tsupport d.bump.value) ∪
    ReturnCharacteristicBackground.backgroundRegion d.schedule

theorem spatialRegion_compact (d : Geometry ω) : IsCompact (spatialRegion d) :=
  ((isClosed_tsupport _).isCompact.union (isClosed_tsupport _).isCompact).union
    (ReturnCharacteristicBackground.backgroundRegion_compact d.schedule)

theorem spatialRegion_subset (d : Geometry ω) : spatialRegion d ⊆ ω :=
  union_subset (union_subset d.schedule.χ_support d.bump.localized)
    (ReturnCharacteristicBackground.backgroundRegion_subset d.schedule)

theorem localizedForce_spatial_tsupport (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) :
    tsupport ((localizedForce d v₀ v₁).value t) ⊆ toTorus ⁻¹' spatialRegion d := by
  apply (force_tsupport_subset (background d) (rawState d v₀ v₁) (rawForce d v₀ v₁) t).trans
  apply union_subset
  · intro x hx
    exact Or.inl (ReturnMeanConnection.control_tsupport_subset _ _ _ _ t hx)
  · intro x hx
    exact Or.inr (ReturnCharacteristicBackground.U_curl_tsupport d.schedule t hx)

theorem localizedForce_quotient_tsupport (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) :
    tsupport (vectorContinuous (ofPeriodicPlanar ((localizedForce d v₀ v₁).value t)
      ((localizedForce d v₀ v₁).slice_smooth t) ((localizedForce d v₀ v₁).periodic t))) ⊆
        spatialRegion d :=
  GlobalBackgroundForces.quotient_tsupport_subset _ _ _ _
    (spatialRegion_compact d).isClosed (localizedForce_spatial_tsupport d v₀ v₁ t)

def timeRegion (d : Geometry ω) : Set ℝ := ReturnMeanTimeSupport.timeRegion d.schedule

theorem timeRegion_compact (d : Geometry ω) : IsCompact (timeRegion d) :=
  ReturnMeanTimeSupport.timeRegion_compact d.schedule

theorem timeRegion_subset (d : Geometry ω) : timeRegion d ⊆ Ioo (0 : ℝ) 1 :=
  ReturnMeanTimeSupport.timeRegion_subset d.schedule

theorem localizedForce_time_tsupport (d : Geometry ω) (v₀ v₁ : Endpoint) :
    tsupport (localizedForce d v₀ v₁).value ⊆ timeRegion d := by
  apply (force_time_tsupport_subset (background d) (rawState d v₀ v₁) (rawForce d v₀ v₁)).trans
  apply union_subset
  · exact ReturnMeanTimeSupport.control_time_tsupport _ _ _ _
      v₀.smooth v₁.smooth v₀.periodic v₁.periodic
  · intro t ht
    exact Or.inr ht

def quotientForce (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) : C(Torus, Plane) :=
  PhysicalMean.quotient ((localizedForce d v₀ v₁).value t)
    ((localizedForce d v₀ v₁).slice_smooth t) ((localizedForce d v₀ v₁).periodic t)

theorem quotientForce_joint_tsupport (d : Geometry ω) (v₀ v₁ : Endpoint) :
    tsupport (fun q : ℝ × Torus => quotientForce d v₀ v₁ q.1 q.2) ⊆
      timeRegion d ×ˢ spatialRegion d := by
  apply closure_minimal _ ((timeRegion_compact d).isClosed.prod (spatialRegion_compact d).isClosed)
  rintro ⟨t, q⟩ hq
  obtain ⟨x, rfl⟩ := toTorus_surjective q
  have hx : (localizedForce d v₀ v₁).value t x ≠ 0 := hq
  constructor
  · apply localizedForce_time_tsupport d v₀ v₁
    apply subset_tsupport
    intro hz
    exact hx (congrFun hz x)
  · exact localizedForce_spatial_tsupport d v₀ v₁ t (subset_tsupport _ hx)

theorem quotientForce_hasCompactSupport (d : Geometry ω) (v₀ v₁ : Endpoint) :
    HasCompactSupport (fun q : ℝ × Torus => quotientForce d v₀ v₁ q.1 q.2) :=
  ((timeRegion_compact d).prod (spatialRegion_compact d)).of_isClosed_subset
    (isClosed_tsupport _) (quotientForce_joint_tsupport d v₀ v₁)

theorem quotientForce_localized (d : Geometry ω) (v₀ v₁ : Endpoint) :
    tsupport (fun q : ℝ × Torus => quotientForce d v₀ v₁ q.1 q.2) ⊆
      Ioo (0 : ℝ) 1 ×ˢ ω :=
  (quotientForce_joint_tsupport d v₀ v₁).trans
    (prod_mono (timeRegion_subset d) (spatialRegion_subset d))

/-- The initial idle interval is chosen before either endpoint. -/
theorem exists_common_initial_plateau (d : Geometry ω) :
    ∃ l r : ℝ, (0 : ℝ) ∈ Ioo l r ∧ ∀ t ∈ Ioo l r, ∀ v₀ v₁ : Endpoint,
      (connectedState d v₀ v₁).value t = v₀.value := by
  obtain ⟨l, r, h0, hp⟩ := ReturnMeanTimeSupport.exists_common_initial_plateau d.schedule d.bump
  refine ⟨l, r, h0, ?_⟩
  intro t ht v₀ v₁
  have he : (rawState d v₀ v₁).value t = v₀.value := hp t ht v₀.value v₁.value
  have hd : ∀ x, divergence ((rawState d v₀ v₁).value t) x = 0 := by
    rw [he]
    exact v₀.solenoidal
  exact (state_eq_of_divergence_zero _ t hd).trans he

theorem exists_common_final_plateau (d : Geometry ω) :
    ∃ l r : ℝ, (1 : ℝ) ∈ Ioo l r ∧ ∀ t ∈ Ioo l r, ∀ v₀ v₁ : Endpoint,
      physicalMean v₁.value = physicalMean v₀.value →
        (connectedState d v₀ v₁).value t = v₁.value := by
  obtain ⟨l, r, h1, hp⟩ := ReturnMeanTimeSupport.exists_common_final_plateau d.schedule d.bump
  refine ⟨l, r, h1, ?_⟩
  intro t ht v₀ v₁ hm
  have he : (rawState d v₀ v₁).value t = v₁.value := hp t ht v₀.value v₁.value hm
  have hd : ∀ x, divergence ((rawState d v₀ v₁).value t) x = 0 := by
    rw [he]
    exact v₁.solenoidal
  exact (state_eq_of_divergence_zero _ t hd).trans he

end FlowAnalysis.ConstructedLinearConnection
