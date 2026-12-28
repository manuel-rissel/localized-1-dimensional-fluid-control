module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AutonomousVorticityCompatibility
public import FlowAnalysis.AutonomousVorticityInvariants
public import FlowAnalysis.ScalarVorticity
public import FlowAnalysis.PhysicalVorticityUniqueness
public import FlowAnalysis.LinearizedReturn
public import FlowAnalysis.SmoothVelocityHodge

@[expose] public section

/-!
# Actual smooth spatial velocity reconstructed from the characteristic evolution

The constructed Eulerian vorticity retains its actual zero mean and scalar
encoding. Applying the independently constructed real Biot--Savart map and
adding the retained constant mean gives a specific smooth real periodic
velocity at each time. Its divergence, mean, curl and all-order Sobolev
realizations are proved, and smooth solenoidal initial velocity is recovered
exactly. Joint space-time smoothness and the velocity evolution equation are
not asserted here.
-/

noncomputable section

namespace FlowAnalysis.AutonomousVelocity

open Set MeasureTheory RealSmoothSobolev AutonomousVorticityEvolution
open AutonomousVorticityCompatibility AutonomousVorticityInvariants VorticityInvariants
open ScalarVorticity PhysicalMean PhysicalStress GlobalVectorCalculus SmoothVelocityHodge

abbrev Plane := ℝ × ℝ

/-- Actual Eulerian vorticity has the same Haar mean as its initial datum. -/
theorem eulerian_mean (U : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w : Space m) (c : Plane) (t : ℝ) :
    meanCLM m (eulerian U hdiv m w c t) = meanCLM m w := by
  rw [eulerian, AutonomousVorticityEvolution.transport,
    meanCLM_pullback (background U) hdiv m (-(BoundedIdentityClock.clock t)), lagrangian_mean]

/-- Scalar encoding survives the actual inverse flow pullback. -/
theorem eulerian_scalar (U : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w : Space m) (c : Plane) (hw : secondCLM m w = 0) (t : ℝ) :
    secondCLM m (eulerian U hdiv m w c t) = 0 := by
  apply secondCLM_pullback_zero
  exact lagrangian_scalar U hdiv m w c hw t

theorem eulerianField_mean_zero (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (hw : physicalMean (w : Plane → Plane) = 0) (t : ℝ) :
    physicalMean (eulerianField U w hdiv c t : Plane → Plane) = 0 := by
  apply (physicalMean_zero_iff 0 _ (smooth _) (periodic _)).mpr
  change meanCLM 0 (ofSmooth 0 (eulerianField U w hdiv c t)) = 0
  rw [ofSmooth_eulerianField, eulerian_mean]
  exact meanCLM_ofSmooth_zero 0 w hw

/-- The entire smooth physical second component vanishes, not just almost
 everywhere: injectivity of the actual smooth realization supplies the bridge. -/
theorem eulerianField_second_zero (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (hw : ∀ x, ((w : Plane → Plane) x).2 = 0) (t : ℝ) (x : Plane) :
    ((eulerianField U w hdiv c t : Plane → Plane) x).2 = 0 := by
  have hs : secondCLM 0 (ofSmooth 0 (eulerianField U w hdiv c t)) = 0 := by
    rw [ofSmooth_eulerianField]
    exact eulerian_scalar U hdiv 0 (ofSmooth 0 w) c (secondCLM_ofSmooth_zero 0 w hw) t
  have hp := (projection_eq_self_iff 0 _).mpr hs
  rw [projection_ofSmooth] at hp
  have he := ofSmooth_injective 0 hp
  have hx := congrArg (fun v : SmoothField => ((v : Plane → Plane) x).2) he
  exact hx.symm

/-- Actual physical velocity: the constructed inverse curl plus the retained mean. -/
def velocityField (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) : SmoothField :=
  RealBiotSavart.smoothOperator (eulerianField U w hdiv c t) + constantField c

@[simp] theorem velocityField_apply (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) (x : Plane) :
    (velocityField U w hdiv c t : Plane → Plane) x =
      RealVorticity.physicalBiot (eulerianField U w hdiv c t) (smooth _) (periodic _) x + c := rfl

theorem velocityField_divergence (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) (x : Plane) :
    divergence (velocityField U w hdiv c t : Plane → Plane) x = 0 := by
  change divergence (fun y => (RealBiotSavart.smoothOperator (eulerianField U w hdiv c t) :
    Plane → Plane) y + (constantField c : Plane → Plane) y) x = 0
  rw [LinearizedReturn.physical_divergence_add (smooth _) (smooth _),
    constantField_divergence, add_zero]
  exact RealCurl.physicalBiot_divergence _ (smooth _) (periodic _) x

theorem physicalMean_constant (c : Plane) : physicalMean (constantField c : Plane → Plane) = c := by
  change (∫ _x in Periodization.cell 1, c) = c
  rw [setIntegral_const, PeriodicSobolev.cell_volume_real zero_lt_one, one_pow, one_smul]

theorem velocityField_mean (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) : physicalMean (velocityField U w hdiv c t : Plane → Plane) = c := by
  change physicalMean (fun y => (RealBiotSavart.smoothOperator (eulerianField U w hdiv c t) :
    Plane → Plane) y + (constantField c : Plane → Plane) y) = c
  rw [physicalMean_add _ _ (smooth _).continuous (smooth _).continuous,
    physicalMean_constant]
  have hz := RealCurl.physicalBiot_mean_zero (eulerianField U w hdiv c t) (smooth _) (periodic _)
  change physicalMean (RealBiotSavart.smoothOperator (eulerianField U w hdiv c t) : Plane → Plane) = 0 at hz
  rw [hz, zero_add]

theorem velocityField_curl (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (hw : physicalMean (w : Plane → Plane) = 0) (t : ℝ) (x : Plane) :
    planarCurl (velocityField U w hdiv c t : Plane → Plane) x =
      ((eulerianField U w hdiv c t : Plane → Plane) x).1 := by
  change planarCurl (fun y => (RealBiotSavart.smoothOperator (eulerianField U w hdiv c t) :
    Plane → Plane) y + (constantField c : Plane → Plane) y) x = _
  rw [planarCurl_add (smooth _) (smooth _)]
  have hc : planarCurl (constantField c : Plane → Plane) x = 0 := by
    simp [constantField, planarCurl, directional]
  rw [hc, add_zero]
  change planarCurl (RealVorticity.physicalBiot _ (smooth _) (periodic _)) x = _
  rw [RealCurl.physicalBiot_curl, eulerianField_mean_zero U w hdiv c hw t]
  simp

/-- The encoded curl of the constructed velocity is exactly the actual
Eulerian vorticity field. -/
theorem velocityField_physicalCurl (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (hmean : physicalMean (w : Plane → Plane) = 0)
    (hscalar : ∀ x, ((w : Plane → Plane) x).2 = 0) (t : ℝ) :
    RealCurl.physicalCurl (velocityField U w hdiv c t) =
      (eulerianField U w hdiv c t : Plane → Plane) := by
  funext x
  apply Prod.ext
  · exact velocityField_curl U w hdiv c hmean t x
  · exact (eulerianField_second_zero U w hdiv c hscalar t x).symm

/-- At every order the representative is the actual inverse-curl operator
applied to the already constructed Eulerian trajectory, plus the mean. -/
theorem ofSmooth_velocityField (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) (m : ℕ) :
    ofSmooth m (velocityField U w hdiv c t) =
      RealBiotSavart.sameOrder m (eulerian U hdiv m (ofSmooth m w) c t) + constant m c := by
  rw [velocityField, map_add, ← RealBiotSavart.sameOrder_ofSmooth,
    ofSmooth_eulerianField, constant_apply]

/-- The one-order smoothing identification also holds before lowering the
velocity back to the vorticity regularity level. -/
theorem ofSmooth_velocityField_succ (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) (m : ℕ) :
    ofSmooth (m + 1) (velocityField U w hdiv c t) =
      RealBiotSavart.biot m (eulerian U hdiv m (ofSmooth m w) c t) + constant (m + 1) c := by
  rw [velocityField, map_add, ← RealBiotSavart.biot_ofSmooth,
    ofSmooth_eulerianField, constant_apply]

theorem velocityField_sobolev_continuous (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (m : ℕ) :
    Continuous (fun t => ofSmooth m (velocityField U w hdiv c t)) := by
  simp only [ofSmooth_velocityField]
  exact ((RealBiotSavart.sameOrder m).continuous.comp
    (eulerian_continuous U hdiv m (ofSmooth m w) c)).add continuous_const

/-- Starting from a smooth solenoidal velocity, the constructed physical
velocity has exactly that initial value. -/
theorem velocityField_initial_from_velocity (U v : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0) :
    velocityField U (RealCurl.smoothOperator v) hdiv (physicalMean v) 0 = v := by
  apply eq_of_divergence_curl_mean
  · exact velocityField_divergence U _ hdiv _ 0
  · exact hv
  · intro x
    rw [velocityField_curl U _ hdiv _ (curlField_mean_zero v), eulerianField_initial]
    rfl
  · exact velocityField_mean U _ hdiv _ 0

end FlowAnalysis.AutonomousVelocity
