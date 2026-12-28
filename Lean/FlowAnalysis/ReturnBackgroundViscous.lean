module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ReturnBackgroundEuler
public import FlowAnalysis.PhysicalMean

@[expose] public section

/-!
# The actual localized viscous field of the constructed return background

The viscous field is the genuine componentwise negative Laplacian of the
actual return velocity.  Its canonical gradient decomposition identifies
it with a local expression in the original physical source.  Its support,
zero mean, divergence zero and full-Leray fixed-point property follow
without any Navier--Stokes solution-theory input.
-/

noncomputable section

namespace FlowAnalysis.ReturnBackgroundViscous

open Set Periodization LocalTorusForcing TorusFourier TorusSobolev TorusSmooth
open SobolevLens CoreTransportSobolev PhysicalStress ViscousProfiles
open GlobalVectorCalculus GlobalBackgroundForces GlobalBackgroundEvolution
open ReturnCharacteristicData ReturnCharacteristicBackground ReturnBackgroundSource

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

def field (d : Data ω) (t : ℝ) : Plane → Plane := negativeLaplacian (U d t)

theorem field_slice_smooth (d : Data ω) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (field d t) := negativeLaplacian_contDiff (U_slice_contDiff d t)

theorem field_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    field d t (x + shift 1 k) = field d t x := negativeLaplacian_periodic (U_periodic d t) x k

theorem field_joint_smooth (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (field d)) := by
  have h₁₁ := ParametricHelmholtz.spatialDerivative_joint_contDiff
    (F := fun t x => fderiv ℝ (fun y => (U d t y).1) x (1, 0))
    (ParametricHelmholtz.spatialDerivative_joint_contDiff
      (F := fun t x => (U d t x).1) (U_contDiff d).fst (1, 0)) (1, 0)
  have h₁₂ := ParametricHelmholtz.spatialDerivative_joint_contDiff
    (F := fun t x => fderiv ℝ (fun y => (U d t y).1) x (0, 1))
    (ParametricHelmholtz.spatialDerivative_joint_contDiff
      (F := fun t x => (U d t x).1) (U_contDiff d).fst (0, 1)) (0, 1)
  have h₂₁ := ParametricHelmholtz.spatialDerivative_joint_contDiff
    (F := fun t x => fderiv ℝ (fun y => (U d t y).2) x (1, 0))
    (ParametricHelmholtz.spatialDerivative_joint_contDiff
      (F := fun t x => (U d t x).2) (U_contDiff d).snd (1, 0)) (1, 0)
  have h₂₂ := ParametricHelmholtz.spatialDerivative_joint_contDiff
    (F := fun t x => fderiv ℝ (fun y => (U d t y).2) x (0, 1))
    (ParametricHelmholtz.spatialDerivative_joint_contDiff
      (F := fun t x => (U d t x).2) (U_contDiff d).snd (0, 1)) (0, 1)
  exact (h₁₁.add h₁₂).neg.prodMk (h₂₁.add h₂₂).neg

theorem field_eq_local (d : Data ω) (t : ℝ) :
    field d t = fun x => negativeLaplacian (source d t) x +
      PeriodicStationarity.planarGradient (divergence (source d t)) x :=
  negativeLaplacian_eq_local_representative (U_slice_contDiff d t) (source_slice_smooth d t)
    (potential_smooth d t) (U_divergence d t) (U_decomposition d t)

theorem field_divergence (d : Data ω) (t : ℝ) (x : Plane) : divergence (field d t) x = 0 :=
  negativeLaplacian_divergence (U d t) (U_slice_contDiff d t) (U_periodic d t) (U_divergence d t) x

def realization (d : Data ω) (m : ℕ) (t : ℝ) : Sobolev (m : ℝ) :=
  planarSobolev m (field d t) (field_slice_smooth d t) (field_periodic d t)

theorem realization_eq_viscousSobolev (d : Data ω) (m : ℕ) (t : ℝ) :
    realization d m t = viscousSobolev m (U d t) (U_slice_contDiff d t) (U_periodic d t) := rfl

theorem realization_contDiff (d : Data ω) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (realization d m) :=
  SmoothSobolevFamily.contDiff_planarSobolev m (field d) (field_joint_smooth d) (field_periodic d)

theorem field_mean_zero (d : Data ω) (m : ℕ) (t : ℝ) : mean (realization d m t).1 = 0 :=
  ActuatorMean.viscousSobolev_mean_zero m (U d t) (U_slice_contDiff d t) (U_periodic d t)

theorem field_physicalMean_zero (d : Data ω) (t : ℝ) :
    PhysicalMean.physicalMean (field d t) = 0 :=
  (PhysicalMean.physicalMean_zero_iff 0 _ (field_slice_smooth d t)
    (field_periodic d t)).mpr (field_mean_zero d 0 t)

theorem projection_realization (d : Data ω) (m : ℕ) (t : ℝ) :
    projection (m : ℝ) (realization d m t) = realization d m t :=
  projection_viscousSobolev m (U d t) (U_slice_contDiff d t) (U_periodic d t) (U_divergence d t)

theorem field_tsupport (d : Data ω) (t : ℝ) :
    tsupport (field d t) ⊆ toTorus ⁻¹' backgroundRegion d :=
  (negativeLaplacian_tsupport_subset_of_decomposition (U_slice_contDiff d t)
    (source_slice_smooth d t) (potential_smooth d t) (U_divergence d t)
    (U_decomposition d t)).trans (source_tsupport d t)

theorem field_quotient_tsupport (d : Data ω) (t : ℝ) :
    tsupport (vectorContinuous (ofPeriodicPlanar (field d t)
      (field_slice_smooth d t) (field_periodic d t))) ⊆ backgroundRegion d :=
  quotient_tsupport_subset _ _ _ _ (wordRegion_closed d.word) (field_tsupport d t)

theorem field_time_tsupport (d : Data ω) : tsupport (field d) ⊆ tsupport (U d) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro t ht
  by_contra hn
  have hz : U d t = 0 := image_eq_zero_of_notMem_tsupport hn
  apply ht
  funext x
  simp [field, hz, negativeLaplacian, scalarNegativeLaplacian, Concentration.directionalWord]

theorem field_time_tsupport_subset (d : Data ω) : tsupport (field d) ⊆ Ioo (0 : ℝ) 1 :=
  (field_time_tsupport d).trans (U_tsupport_subset d)

theorem field_hasCompactSupport (d : Data ω) : HasCompactSupport (field d) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((field_time_tsupport_subset d).trans Ioo_subset_Icc_self)

theorem field_joint_tsupport (d : Data ω) :
    tsupport (Function.uncurry (field d)) ⊆
      tsupport (U d) ×ˢ (toTorus ⁻¹' backgroundRegion d) := by
  apply closure_minimal _ ((isClosed_tsupport _).prod
    ((wordRegion_closed d.word).preimage toTorus_continuous))
  rintro ⟨t, x⟩ hx
  constructor
  · apply field_time_tsupport d
    apply subset_tsupport
    intro hz
    exact hx (congrFun hz x)
  · exact field_tsupport d t (subset_tsupport _ hx)

end FlowAnalysis.ReturnBackgroundViscous
