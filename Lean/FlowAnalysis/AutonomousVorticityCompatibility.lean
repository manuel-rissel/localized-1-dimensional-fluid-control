module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AutonomousVorticityEvolution
public import FlowAnalysis.SobolevSmoothReconstruction
public import FlowAnalysis.RealSobolevReality

@[expose] public section

/-!
# Compatibility and smooth spatial reconstruction of the constructed vorticity evolution

Lowering the actual Sobolev order commutes with every independently defined
factor in the characteristic coefficient: flow pullback, Biot--Savart,
multiplication by the gradient of the background curl, and the constant mean.
Uniqueness of the actual Peano--Baker evolution then identifies the solutions
at all orders. The compatible family has one actual L2 representative, in all
Sobolev orders, and therefore an actual smooth real periodic spatial field.

The Eulerian family is the actual inverse flow pullback of this characteristic
family. It is continuous at every Sobolev order. Spatial smoothness is proved
at each time; joint space-time smoothness is not asserted by this module.
-/

noncomputable section

namespace FlowAnalysis.AutonomousVorticityCompatibility

open Set TorusFourier TorusSobolev RealSmoothSobolev RealSobolevScale
open AutonomousVorticityEvolution BoundedIdentityClock
open SobolevSmoothReconstruction
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- The actual product-space inclusion retains the velocity-mean coordinate. -/
def stateLower (m n : ℕ) (hmn : m ≤ n) : State n →L[ℝ] State m :=
  (lower m n hmn).prodMap (ContinuousLinearMap.id ℝ Plane)

@[simp] theorem stateLower_apply (m n : ℕ) (hmn : m ≤ n) (q : State n) :
    stateLower m n hmn q = (lower m n hmn q.1, q.2) := rfl

/-- Actual flow pullback is independent of the chosen regularity level. -/
theorem transport_lower (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m n : ℕ) (hmn : m ≤ n) (t : ℝ) :
    (lower m n hmn).comp (transport U hdiv n t) =
      (transport U hdiv m t).comp (lower m n hmn) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense n).equalizer
    ((lower m n hmn).continuous.comp (transport U hdiv n t).continuous)
    ((transport U hdiv m t).continuous.comp (lower m n hmn).continuous)
  funext v
  simp only [Function.comp_apply, transport, lower_ofSmooth]
  rw [FlowSobolevGroup.pullback_ofSmooth (background U) hdiv n t v,
    lower_ofSmooth, FlowSobolevGroup.pullback_ofSmooth (background U) hdiv m t v]

theorem transport_lower_apply (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (v : Space n) :
    lower m n hmn (transport U hdiv n t v) =
      transport U hdiv m t (lower m n hmn v) :=
  DFunLike.congr_fun (transport_lower U hdiv m n hmn t) v

/-- The zeroth-order view of the actual inverse curl is also compatible. -/
theorem biot_lower (m n : ℕ) (hmn : m ≤ n) :
    (lower m n hmn).comp (RealBiotSavart.sameOrder n) =
      (RealBiotSavart.sameOrder m).comp (lower m n hmn) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense n).equalizer
    ((lower m n hmn).continuous.comp (RealBiotSavart.sameOrder n).continuous)
    ((RealBiotSavart.sameOrder m).continuous.comp (lower m n hmn).continuous)
  funext v
  simp only [Function.comp_apply, RealBiotSavart.sameOrder_ofSmooth, lower_ofSmooth]

theorem biot_lower_apply (m n : ℕ) (hmn : m ≤ n) (v : Space n) :
    lower m n hmn (RealBiotSavart.sameOrder n v) =
      RealBiotSavart.sameOrder m (lower m n hmn v) :=
  DFunLike.congr_fun (biot_lower m n hmn) v

/-- Compatibility of the actual multiplication coefficient follows from
agreement on the dense physical smooth domain. -/
theorem coupling_lower (U : SmoothField) (m n : ℕ) (hmn : m ≤ n) :
    (lower m n hmn).comp (LinearizedVorticityCoupling.operator U n) =
      (LinearizedVorticityCoupling.operator U m).comp (lower m n hmn) :=
  lower_extendOperator m n m n hmn hmn (LinearizedVorticityCoupling.smoothOperator U)
    (LinearizedVorticityCoupling.smoothOperator_bounded U m)
    (LinearizedVorticityCoupling.smoothOperator_bounded U n)

theorem coupling_lower_apply (U : SmoothField) (m n : ℕ) (hmn : m ≤ n) (v : Space n) :
    lower m n hmn (LinearizedVorticityCoupling.operator U n v) =
      LinearizedVorticityCoupling.operator U m (lower m n hmn v) :=
  DFunLike.congr_fun (coupling_lower U m n hmn) v

theorem constant_lower (m n : ℕ) (hmn : m ≤ n) (c : Plane) :
    lower m n hmn (constant n c) = constant m c := by
  simp only [constant_apply, lower_ofSmooth]

/-- All factors, including the separately retained mean, commute with the
actual product-space Sobolev inclusion. -/
theorem rawCoefficient_lower_apply (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (q : State n) :
    stateLower m n hmn (rawCoefficient U hdiv n t q) =
      rawCoefficient U hdiv m t (stateLower m n hmn q) := by
  have hi : lower m n hmn
      (RealBiotSavart.sameOrder n (transport U hdiv n (-t) q.1) + constant n q.2) =
      RealBiotSavart.sameOrder m (transport U hdiv m (-t) (lower m n hmn q.1)) + constant m q.2 := by
    rw [map_add, biot_lower_apply, transport_lower_apply, constant_lower]
  have ho : lower m n hmn
      (-transport U hdiv n t (LinearizedVorticityCoupling.operator U n
        (RealBiotSavart.sameOrder n (transport U hdiv n (-t) q.1) + constant n q.2))) =
      -transport U hdiv m t (LinearizedVorticityCoupling.operator U m
        (RealBiotSavart.sameOrder m (transport U hdiv m (-t) (lower m n hmn q.1)) + constant m q.2)) := by
    rw [ContinuousLinearMap.map_neg (lower m n hmn), transport_lower_apply U hdiv m n hmn t,
      coupling_lower_apply U m n hmn, hi]
  calc
    _ = stateLower m n hmn
        (-transport U hdiv n t (LinearizedVorticityCoupling.operator U n
          (RealBiotSavart.sameOrder n (transport U hdiv n (-t) q.1) + constant n q.2)), 0) :=
      congrArg (stateLower m n hmn) (rawCoefficient_apply U hdiv n t q)
    _ = (lower m n hmn (-transport U hdiv n t (LinearizedVorticityCoupling.operator U n
        (RealBiotSavart.sameOrder n (transport U hdiv n (-t) q.1) + constant n q.2))), 0) :=
      stateLower_apply m n hmn _
    _ = (-transport U hdiv m t (LinearizedVorticityCoupling.operator U m
        (RealBiotSavart.sameOrder m (transport U hdiv m (-t) (lower m n hmn q.1)) + constant m q.2)), 0) :=
      congrArg (fun v : Space m => (v, (0 : Plane))) ho
    _ = rawCoefficient U hdiv m t (lower m n hmn q.1, q.2) :=
      (rawCoefficient_apply U hdiv m t (lower m n hmn q.1, q.2)).symm
    _ = _ := congrArg (rawCoefficient U hdiv m t) (stateLower_apply m n hmn q).symm

theorem coefficient_lower_apply (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (q : State n) :
    stateLower m n hmn (coefficient U hdiv n t q) =
      coefficient U hdiv m t (stateLower m n hmn q) :=
  rawCoefficient_lower_apply U hdiv m n hmn (clock t) q

/-- The actually constructed solutions agree across Sobolev orders. -/
theorem state_lower (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m n : ℕ) (hmn : m ≤ n) (w : Space n) (c : Plane) (t : ℝ) :
    stateLower m n hmn (state U hdiv n w c t) =
      state U hdiv m (lower m n hmn w) c t := by
  have h := StrongLinearEvolution.solutionFrom_intertwine
    (coefficient U hdiv n) (coefficient U hdiv m)
    (coefficient_strong_continuous U hdiv n) (coefficient_strong_continuous U hdiv m)
    (bound U hdiv n) (bound U hdiv m) (bound_nonneg U hdiv n) (bound_nonneg U hdiv m)
    (coefficient_norm_le U hdiv n) (coefficient_norm_le U hdiv m)
    (stateLower m n hmn) (coefficient_lower_apply U hdiv m n hmn) 0 t (w, c)
  simpa only [StrongLinearEvolution.solutionFrom, zero_add, sub_zero, stateLower_apply,
    state] using h

theorem lagrangian_lower (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m n : ℕ) (hmn : m ≤ n) (w : Space n) (c : Plane) (t : ℝ) :
    lower m n hmn (lagrangian U hdiv n w c t) =
      lagrangian U hdiv m (lower m n hmn w) c t :=
  congrArg Prod.fst (state_lower U hdiv m n hmn w c t)

/-- Eulerian vorticity is the actual inverse characteristic pullback. -/
def eulerian (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w : Space m) (c : Plane) (t : ℝ) : Space m :=
  transport U hdiv m (-(clock t)) (lagrangian U hdiv m w c t)

@[simp] theorem eulerian_initial (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w : Space m) (c : Plane) : eulerian U hdiv m w c 0 = w := by
  simp only [eulerian, clock_zero, neg_zero, lagrangian_initial, transport]
  rw [FlowSobolevGroup.pullback_zero (background U) hdiv m]
  rfl

/-- Actual inverse pullback remains strongly continuous after the bounded
smooth time substitution. -/
theorem eulerian_continuous (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w : Space m) (c : Plane) : Continuous (eulerian U hdiv m w c) := by
  obtain ⟨C, _, hb⟩ := FlowSobolevGroup.exists_compact_opNorm_bound
    (background U) hdiv m (Icc (-3 : ℝ) 3) isCompact_Icc
  apply StrongLinearEvolution.continuous_apply (fun t => transport U hdiv m (-(clock t)))
    (fun x => (FlowSobolevGroup.continuous_pullback (background U) hdiv m x).comp
      clock_contDiff.continuous.neg) C
  · intro t
    apply hb
    have ht := clock_mem_Icc t
    constructor <;> linarith [ht.1, ht.2]
  · exact (lagrangian_contDiff_one U hdiv m w c).continuous

/-- Compatibility survives the actual Eulerian change of coordinates. -/
theorem eulerian_lower (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m n : ℕ) (hmn : m ≤ n) (w : Space n) (c : Plane) (t : ℝ) :
    lower m n hmn (eulerian U hdiv n w c t) =
      eulerian U hdiv m (lower m n hmn w) c t := by
  simp only [eulerian, transport_lower_apply, lagrangian_lower]


/-- A pointwise version of the actual underlying-function identity, kept
separate so subsequent evolution identities need no unfolding of the series. -/
theorem lower_toL2_apply (m n : ℕ) (hmn : m ≤ n) (v : Space n) :
    toL2 m (lower m n hmn v) = toL2 n v :=
  DFunLike.congr_fun (toL2_lower m n hmn) v

/-- Smooth initial data give the same actual L2 characteristic field at
every regularity level. -/
theorem lagrangian_underlying_compatible (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (c : Plane) (t : ℝ) :
    toL2 m (lagrangian U hdiv m (ofSmooth m w) c t) =
      toL2 0 (lagrangian U hdiv 0 (ofSmooth 0 w) c t) := by
  calc
    _ = toL2 0 (lower 0 m (Nat.zero_le m)
        (lagrangian U hdiv m (ofSmooth m w) c t)) :=
      (lower_toL2_apply 0 m (Nat.zero_le m) _).symm
    _ = _ := by rw [lagrangian_lower, lower_ofSmooth]

def lagrangianBase (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) : TorusL2 :=
  toL2 0 (lagrangian U hdiv 0 (ofSmooth 0 w) c t)

/-- All-order regularity is a conclusion of compatibility, not an input
about the constructed characteristic trajectory. -/
theorem lagrangian_allOrders (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) (m : ℕ) : HasOrder (m : ℝ) (lagrangianBase U w hdiv c t) := by
  rw [lagrangianBase, ← lagrangian_underlying_compatible U w hdiv m c t]
  exact (ambient m (lagrangian U hdiv m (ofSmooth m w) c t)).property

theorem lagrangian_real (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) : TorusReal.IsReal (lagrangianBase U w hdiv c t) :=
  RealSobolevReality.space_isReal 0 (lagrangian U hdiv 0 (ofSmooth 0 w) c t)

/-- A specific actual smooth periodic real spatial representative at each
time, reconstructed from the compatible Peano--Baker solutions. -/
def lagrangianField (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) : SmoothField :=
  ⟨physicalRepresentative (lagrangianBase U w hdiv c t) (lagrangian_allOrders U w hdiv c t),
    physicalRepresentative_contDiff _ _, physicalRepresentative_periodic _ _⟩

/-- The reconstructed physical field realizes the actual constructed
trajectory in every genuine Sobolev order simultaneously. -/
theorem ofSmooth_lagrangianField (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) (m : ℕ) :
    ofSmooth m (lagrangianField U w hdiv c t) = lagrangian U hdiv m (ofSmooth m w) c t := by
  apply toL2_injective m
  rw [toL2_ofSmooth]
  change TorusSmooth.vectorL2 (SobolevLens.ofPeriodicPlanar
    (physicalRepresentative (lagrangianBase U w hdiv c t) (lagrangian_allOrders U w hdiv c t)) _ _) = _
  rw [physicalRepresentative_underlying _ _ (lagrangian_real U w hdiv c t)]
  exact (lagrangian_underlying_compatible U w hdiv m c t).symm

@[simp] theorem lagrangianField_initial (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0) (c : Plane) :
    lagrangianField U w hdiv c 0 = w := by
  apply ofSmooth_injective 0
  rw [ofSmooth_lagrangianField, lagrangian_initial]

/-- The physical representative, when realized in Hm, is the actual C1
characteristic trajectory. No extra time-regularity hypothesis is used. -/
theorem lagrangianField_sobolev_contDiff_one (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (m : ℕ) :
    ContDiff ℝ 1 (fun t => ofSmooth m (lagrangianField U w hdiv c t)) := by
  simp only [ofSmooth_lagrangianField]
  exact lagrangian_contDiff_one U hdiv m (ofSmooth m w) c

/-- The actual Eulerian functions are also independent of regularity level. -/
theorem eulerian_underlying_compatible (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (c : Plane) (t : ℝ) :
    toL2 m (eulerian U hdiv m (ofSmooth m w) c t) =
      toL2 0 (eulerian U hdiv 0 (ofSmooth 0 w) c t) := by
  calc
    _ = toL2 0 (lower 0 m (Nat.zero_le m)
        (eulerian U hdiv m (ofSmooth m w) c t)) :=
      (lower_toL2_apply 0 m (Nat.zero_le m) _).symm
    _ = _ := by rw [eulerian_lower, lower_ofSmooth]

def eulerianBase (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) : TorusL2 :=
  toL2 0 (eulerian U hdiv 0 (ofSmooth 0 w) c t)

theorem eulerian_allOrders (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) (m : ℕ) : HasOrder (m : ℝ) (eulerianBase U w hdiv c t) := by
  rw [eulerianBase, ← eulerian_underlying_compatible U w hdiv m c t]
  exact (ambient m (eulerian U hdiv m (ofSmooth m w) c t)).property

theorem eulerian_real (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) : TorusReal.IsReal (eulerianBase U w hdiv c t) :=
  RealSobolevReality.space_isReal 0 (eulerian U hdiv 0 (ofSmooth 0 w) c t)

def eulerianField (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) : SmoothField :=
  ⟨physicalRepresentative (eulerianBase U w hdiv c t) (eulerian_allOrders U w hdiv c t),
    physicalRepresentative_contDiff _ _, physicalRepresentative_periodic _ _⟩

theorem ofSmooth_eulerianField (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) (m : ℕ) :
    ofSmooth m (eulerianField U w hdiv c t) = eulerian U hdiv m (ofSmooth m w) c t := by
  apply toL2_injective m
  rw [toL2_ofSmooth]
  change TorusSmooth.vectorL2 (SobolevLens.ofPeriodicPlanar
    (physicalRepresentative (eulerianBase U w hdiv c t) (eulerian_allOrders U w hdiv c t)) _ _) = _
  rw [physicalRepresentative_underlying _ _ (eulerian_real U w hdiv c t)]
  exact (eulerian_underlying_compatible U w hdiv m c t).symm

@[simp] theorem eulerianField_initial (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0) (c : Plane) :
    eulerianField U w hdiv c 0 = w := by
  apply ofSmooth_injective 0
  rw [ofSmooth_eulerianField, eulerian_initial]

/-- The reconstructed Eulerian representative is continuous in every
actual Sobolev norm. -/
theorem eulerianField_sobolev_continuous (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (m : ℕ) :
    Continuous (fun t => ofSmooth m (eulerianField U w hdiv c t)) := by
  simp only [ofSmooth_eulerianField]
  exact eulerian_continuous U hdiv m (ofSmooth m w) c

/-- The reconstructed physical fields obey the exact spatial pullback
identity, at every point and every time. -/
theorem eulerianField_eq_pullback (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) :
    eulerianField U w hdiv c t = FlowSobolevGroup.smoothPullback (background U) hdiv
      (-(clock t)) (lagrangianField U w hdiv c t) := by
  apply ofSmooth_injective 0
  rw [ofSmooth_eulerianField,
    ← FlowSobolevGroup.pullback_ofSmooth (background U) hdiv 0 (-(clock t))
      (lagrangianField U w hdiv c t), ofSmooth_lagrangianField]
  rfl

theorem eulerianField_apply (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (c : Plane) (t : ℝ) (x : Plane) :
    (eulerianField U w hdiv c t : Plane → Plane) x =
      (lagrangianField U w hdiv c t : Plane → Plane)
        (PeriodicForwardFlow.flow (background U) (-(clock t)) x) := by
  rw [eulerianField_eq_pullback]
  exact FlowSobolevGroup.smoothPullback_apply (background U) hdiv (-(clock t))
    (lagrangianField U w hdiv c t) x

end FlowAnalysis.AutonomousVorticityCompatibility
