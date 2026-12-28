module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PhysicalMatching
public import ControlFoundations.SobolevNorm

/-!
# Exact finite-dimensional observations in the physical Sobolev norm

The trajectory can be controlled at any integer order m ≥ r. We evaluate
its endpoint in the physical Hʳ space and use the real L² pairings only
for the observations. The closure of the smooth mean-zero directions is
taken in Hʳ. The right inverse for the observations lands in the smooth
directions and is continuous even in the stronger Hᵐ norm.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SobolevObservations

open Set FlowAnalysis Registry RealSmoothSobolev PhysicalPhaseSpace TorusSobolev
open PhysicalControlMomentum RealOrderPhysicalTrajectories PeriodRoughControlFamilies
open PhysicalObservations (strong physical P mem_strong_iff sameProjection_iff)

attribute [local irreducible] TorusSobolev.HasOrder

abbrev H (r : ℕ) := PeriodRealSobolev.Space period_pos (r : ℝ)

/-- The inclusion of the physical Hʳ space into the L² observation space. -/
def forget (r : ℕ) : H r →L[ℝ] L2 :=
  (PeriodRealSobolev.inclusion period_pos (r : ℝ) (Nat.cast_nonneg r)).restrictScalars ℝ

theorem hsNorm_eq (r : ℕ) (x : H r) : hsNorm r (forget r x) = period * ‖x‖ := by
  change hsNorm r x.val = _
  rw [SobolevNorm.hsNorm_eq r x, PeriodRealSobolev.volumeNorm]
  exact congrArg (period * ·) (PeriodRealSobolev.physicalNorm_two_pi
    (r : ℝ) (Nat.cast_nonneg r) x)

/-- Return a smooth unit-period field to the physical torus. -/
def field (r : ℕ) : SmoothField →ₗ[ℝ] H r :=
  (PeriodRealSobolev.rescale period_pos (r : ℝ)).toLinearMap.comp (realize r)

theorem forget_field (r : ℕ) (v : SmoothField) :
    forget r (field r v) = physical v := PhysicalObservations.realization_realize r v

/-- The space of compatible variations is independent of the order m
at which the trajectory is constructed. -/
def regular (r : ℕ) : Submodule ℝ (H r) :=
  (strong r).map (PeriodRealSobolev.rescale period_pos (r : ℝ)).toLinearMap

def variations (r : ℕ) : Submodule ℝ (H r) := (regular r).topologicalClosure

theorem mem_regular_iff (r : ℕ) (u : H r) :
    u ∈ regular r ↔ ∃ v : SmoothField, v ∈ solenoidalFields ∧
      PhysicalMean.physicalMean v = 0 ∧ field r v = u := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨v,hv,hm,rfl⟩ := (mem_strong_iff r x).mp hx
    exact ⟨v,hv,hm,rfl⟩
  · rintro ⟨v,hv,hm,rfl⟩
    exact ⟨realize r v,(mem_strong_iff r _).mpr ⟨v,hv,hm,rfl⟩,rfl⟩

/-- Zero mean is retained by limits in Hʳ. -/
theorem forget_variation {r : ℕ} {x : H r} (hx : x ∈ variations r) :
    forget r x ∈ PhysicalObservations.variations := by
  have h : x ∈ closure (regular r : Set (H r)) := hx
  have hc := mem_closure_image (forget r).continuous.continuousAt h
  apply (closure_mono ?_) hc
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv,hm,rfl⟩ := (mem_regular_iff r u).mp hu
  exact (PhysicalObservations.mem_regular_iff _).mpr ⟨v,hv,hm,(forget_field r v).symm⟩

theorem mean_eq_of_sub_mem {r : ℕ} {x y : H r} (hx : x-y ∈ variations r) :
    mean (forget r x) = mean (forget r y) := by
  apply PhysicalObservations.mean_eq_of_sub_mem
  rw [← map_sub]
  exact forget_variation hx

variable {r m : ℕ}

/-- Lower a trajectory in the unit-period coordinates, then rescale
velocity and space. -/
def evaluate (hle : r ≤ m) : Sobolev (m : ℝ) →L[ℝ] H r :=
  (PeriodRealSobolev.rescale period_pos (r : ℝ)).comp
    ((PhysicalSobolevLowering.lowerNat r m hle).restrictScalars ℝ)

theorem evaluate_realize (hle : r ≤ m) (v : SmoothField) :
    evaluate hle (realize m v) = field r v := by
  change PeriodRealSobolev.rescale period_pos (r : ℝ)
    (PhysicalSobolevLowering.lowerNat r m hle (realize m v)) = _
  rw [PhysicalSobolevLowering.lowerNat_realize]
  rfl

def measure (hle : r ≤ m) : smoothStates m →L[ℝ] H r :=
  (evaluate hle).comp (smoothStates m).subtypeL

theorem evaluate_regular (hle : r ≤ m) (x : Sobolev (m : ℝ)) (hx : x ∈ strong m) :
    evaluate hle x ∈ regular r := by
  obtain ⟨v,hv,hm,rfl⟩ := (mem_strong_iff m x).mp hx
  exact (mem_regular_iff r _).mpr ⟨v,hv,hm,(evaluate_realize hle v).symm⟩

def inclusion (hle : r ≤ m) : strong m →L[ℝ] variations r :=
  (evaluate hle).restrict fun x hx => (regular r).le_topologicalClosure
    (evaluate_regular hle x hx)

theorem inclusion_dense (hle : r ≤ m) : DenseRange (inclusion hle) := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hu : (u : H r) ∈ closure (regular r : Set (H r)) := u.property
  obtain ⟨x,hx,hclose⟩ := Metric.mem_closure_iff.mp hu ε hε
  obtain ⟨v,hv,hm,rfl⟩ := (mem_regular_iff r _).mp hx
  let s : strong m := ⟨realize m v,(mem_strong_iff m _).mpr ⟨v,hv,hm,rfl⟩⟩
  refine ⟨inclusion hle s,⟨s,rfl⟩,?_⟩
  change dist (u : H r) (evaluate hle (realize m v)) < ε
  rwa [evaluate_realize]

/-- Approximate a compatible target by smooth fields of the exact same
mean. The norm here is the Hʳ norm of the physical quotient. -/
theorem exists_same_mean (u : H r) (hu : Velocity u.val)
    (b : SmoothField) (hm : mean u.val = mean (physical b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : SmoothField, v ∈ solenoidalFields ∧
      PhysicalMean.physicalMean v = PhysicalMean.physicalMean b ∧
      ‖u - field r v‖ < ε := by
  let z := PeriodRealSobolev.normalize period_pos (r : ℝ) u
  have hr : TorusReal.IsReal z.val := normalize_isReal period_pos _ u hu.1
  have hd : TorusWeakDivergence.IsWeaklySolenoidal z.val :=
    normalize_isWeaklySolenoidal period_pos _ u
      (PhysicalObservations.weaklySolenoidal_period hu.2)
  have hmean : TorusFourier.mean z.val = TorusFourier.mean (realizeReal (r : ℝ) b).val := by
    have hμ : PeriodL2.mean period_pos u.val = PeriodL2.mean period_pos (field r b).val := by
      ext1 i
      exact congrFun (hm.trans (congrArg mean (forget_field r b).symm)) i
    have he : PeriodRealSobolev.normalize period_pos (r : ℝ) (field r b) =
        realizeReal (r : ℝ) b := by
      rw [realizeReal_nat]
      exact PeriodRealSobolev.normalize_rescale period_pos (r : ℝ) (realize r b)
    rw [← he,mean_normalize period_pos _ (field r b)]
    exact (mean_normalize period_pos _ u).trans (congrArg (period⁻¹ • ·) hμ)
  obtain ⟨v,hv,hmean',he⟩ := RealOrderTargetDensity.exists_smooth_same_mean_approximation
    (r : ℝ) z hr hd b hmean (ε / period) (div_pos hε period_pos)
  refine ⟨v,hv,hmean',?_⟩
  have heq : u - field r v =
      PeriodRealSobolev.rescale period_pos (r : ℝ) (z - realizeReal (r : ℝ) v) := by
    rw [map_sub,realizeReal_nat]
    exact congrArg (· - field r v) (PeriodRealSobolev.rescale_normalize period_pos _ u).symm
  rw [heq,PeriodRealSobolev.norm_rescale,mul_comm]
  exact (lt_div_iff₀ period_pos).mp he

theorem target_sub_mem {u : H r} (hu : Velocity u.val)
    (b : SmoothField) (hb : b ∈ solenoidalFields) (hm : mean u.val = mean (physical b)) :
    u - field r b ∈ variations r := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v,hv,hm',he⟩ := exists_same_mean u hu b hm ε hε
  have hz : PhysicalMean.physicalMean (v-b : SmoothField) = 0 :=
    (PhysicalMean.physicalMean_sub v b (smooth v).continuous (smooth b).continuous).trans
      (sub_eq_zero.mpr hm')
  refine ⟨field r v - field r b,(mem_regular_iff r _).mpr
    ⟨v-b,solenoidalFields.sub_mem hv hb,hz,map_sub _ _ _⟩,?_⟩
  rwa [dist_sub_right,dist_eq_norm]

variable (E : Submodule ℝ L2) [FiniteDimensional ℝ E]

/-- An observation on Hʳ with no Sobolev requirement on the test fields. -/
def observe (r : ℕ) := (P E).comp (forget r)

def restricted (r : ℕ) := (observe E r).domRestrict (variations r)

/-- The parameter space for the fixed point is the same as the one
obtained from the original L² formulation. This is equality of ranges,
not just equality of their dimensions. -/
theorem restricted_range_eq (r : ℕ) :
    (restricted E r).range = (PhysicalObservations.restricted E).range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨forget r x,forget_variation x.property⟩,rfl⟩
  · intro p hp
    obtain ⟨R,hR⟩ := PhysicalObservations.exists_correction r E
    let q : (PhysicalObservations.restricted E).range := ⟨p,hp⟩
    refine ⟨inclusion (le_refl r) (R q),?_⟩
    change P E (forget r (evaluate (le_refl r) (R q).val)) = p
    have he : forget r (evaluate (le_refl r) (R q).val) =
        PhysicalObservations.realization r (R q).val := by
      change forget r (PeriodRealSobolev.rescale period_pos (r : ℝ)
        (PhysicalSobolevLowering.lower (r : ℝ) (r : ℝ) le_rfl (R q).val)) = _
      rw [PhysicalSobolevLowering.lower_refl]
      rfl
    rw [he]
    exact hR q

private theorem lift_range {S X Y : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (i : S →L[ℝ] X) (hi : DenseRange i) (Q : X →L[ℝ] Y) :
    ∃ R : Q.range →L[ℝ] S, ∀ p, Q.rangeRestrict (i (R p)) = p := by
  apply Projection.exists_regular_lift i hi Q.rangeRestrict
  intro p
  obtain ⟨x,hx⟩ := p.property
  exact ⟨x,Subtype.ext hx⟩

/-- A simultaneous linear correction continuous in the stronger norm Hᵐ. -/
theorem exists_correction (hle : r ≤ m) :
    ∃ R : (restricted E r).range →L[ℝ] strong m,
      ∀ p, (restricted E r).rangeRestrict (inclusion hle (R p)) = p :=
  lift_range (inclusion hle) (inclusion_dense hle) (restricted E r)

theorem terminal_of_close {u v : H r} {ε : ℝ} (he : ‖v-u‖ < ε / period)
    (hp : observe E r v = observe E r u) :
    Terminal r ε E (forget r v) (forget r u) := by
  refine ⟨SobolevNorm.memHs r v,?_,?_,(sameProjection_iff E _ _).mpr hp⟩
  · rw [← map_sub]
    exact SobolevNorm.memHs r (v-u)
  · rw [← map_sub,hsNorm_eq,mul_comm]
    exact (lt_div_iff₀ period_pos).mp he

/-- The Sobolev approximation uses just one endpoint for both the
norm estimate and all prescribed observations. -/
theorem exact_regular_approximation {u : H r} (hu : Velocity u.val)
    (b : SmoothField) (hb : b ∈ solenoidalFields) (hm : mean u.val = mean (physical b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : SmoothField, v ∈ solenoidalFields ∧ mean (physical v) = mean u.val ∧
      Terminal r ε E (physical v) u.val := by
  let x : variations r := ⟨u - field r b,target_sub_mem hu b hb hm⟩
  let Q := (restricted E r).rangeRestrict
  let i := inclusion (le_refl r)
  obtain ⟨R,hR⟩ := exists_correction E (le_refl r)
  obtain ⟨s,hs,he⟩ := Projection.regular_approximation i (inclusion_dense (le_refl r))
    Q R hR x (ε / period) (div_pos hε period_pos)
  obtain ⟨w,hw,_,hwdef⟩ := (mem_strong_iff r s).mp s.property
  have hwphys : (i s : H r) = field r w := by
    change evaluate (le_refl r) (s : Sobolev _) = _
    rw [← hwdef,evaluate_realize]
  have heq : field r (b+w) - u = (i s : H r) - (x : H r) := by
    change field r (b+w) - u = (i s : H r) - (u-field r b)
    rw [hwphys,map_add]
    abel
  refine ⟨b+w,solenoidalFields.add_mem hb hw,?_,?_⟩
  · rw [← forget_field r]
    apply mean_eq_of_sub_mem (y := u)
    rw [heq]
    exact (variations r).sub_mem (i s).property x.property
  · rw [← forget_field r]
    apply terminal_of_close E (u := u)
    · rw [heq]
      exact he
    · rw [← sub_eq_zero,← map_sub,heq,map_sub,sub_eq_zero]
      exact congrArg Subtype.val hs

/-- Physical statement for a target of arbitrary nonnegative integer order.
Even if E contains constant velocities, the mean and every observation
are preserved simultaneously. This is an approximation by smooth fields,
without a reachability assertion. -/
theorem smooth_exact_observations (r : ℕ) (E : Submodule ℝ L2) [FiniteDimensional ℝ E]
    {u : L2} (hu : Velocity u) (hreg : MemHs r u) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : C(Torus,Registry.Plane), IsSmooth v ∧ (∀ x, divergence (lift v) x = 0) ∧
      mean (toL2 v) = mean u ∧ Terminal r ε E (toL2 v) u := by
  obtain ⟨z,rfl⟩ := (SobolevNorm.memHs_iff r _).mp hreg
  obtain ⟨b,hb,hm,_⟩ := PhysicalObservations.exists_same_mean z.val hu 1 zero_lt_one
  obtain ⟨v,hv,hm',ht⟩ := exact_regular_approximation E (u := z) hu b hb hm ε hε
  refine ⟨PhysicalObservations.representativeField v,?_,?_,?_⟩
  · rw [IsSmooth,PhysicalObservations.lift_representativeField]
    exact PeriodGeometry.smooth _
  · intro x
    rw [PhysicalObservations.lift_representativeField]
    change PhysicalStress.divergence (PeriodGeometry.rescale period_pos v) x = 0
    rw [PeriodDifferential.divergence_rescale]
    exact hv _
  · rw [PhysicalObservations.toL2_representativeField]
    exact ⟨hm',ht⟩

end ControlFoundations.SobolevObservations
