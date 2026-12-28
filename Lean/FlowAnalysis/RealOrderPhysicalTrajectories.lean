module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalSobolevLowering
public import FlowAnalysis.PhysicalTranslatedControl

@[expose] public section

/-!
# Actual physical controlled trajectories at real Sobolev orders

A smooth physical field has an actual realization at every real Fourier
order, obtained by retaining its L2 function and lowering an integer-order
regularity certificate. The realization and physical differential operators
are independent of that auxiliary integer. At natural orders they coincide
with the integer-order definitions.

For nonnegative real order the trajectory structure below states the genuine
projected physical Navier--Stokes equation in that Sobolev space. Lowering an
existing integer-order trajectory retains its physical state, physical force,
time interval and finite set of switches, with the same control coefficients.
No differential operator on arbitrary nonsmooth states is postulated.
-/

noncomputable section

namespace FlowAnalysis.RealOrderPhysicalTrajectories

open Set MeasureTheory RealSmoothSobolev TorusSobolev TorusFourier
open PhysicalStress PhysicalSobolevLowering PhysicalTranslatedControl

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- The actual Fourier realization of a smooth real periodic physical field.
Only the certificate uses the ceiling; the underlying torus function does not. -/
def realizeReal (r : ℝ) : SmoothField →ₗ[ℝ] Sobolev r :=
  ((lower r (Nat.ceil r : ℝ) (Nat.le_ceil r)).restrictScalars ℝ).toLinearMap.comp
    (realize (Nat.ceil r))

@[simp] theorem realizeReal_underlying (r : ℝ) (v : SmoothField) :
    (realizeReal r v).1 = TorusSmooth.vectorL2
      (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v)) := by
  change (lower r (Nat.ceil r : ℝ) (Nat.le_ceil r) (realize (Nat.ceil r) v)).1 = _
  rw [lower_underlying, realize_underlying]

@[simp] theorem realizeReal_nat (m : ℕ) (v : SmoothField) :
    realizeReal (m : ℝ) v = realize m v := by
  apply Subtype.ext
  rw [realizeReal_underlying, realize_underlying]

@[simp] theorem lower_realizeReal (r s : ℝ) (hrs : r ≤ s) (v : SmoothField) :
    lower r s hrs (realizeReal s v) = realizeReal r v := by
  apply Subtype.ext
  simp only [lower_underlying, realizeReal_underlying]

@[simp] theorem lower_realize (r : ℝ) (m : ℕ) (hrm : r ≤ m) (v : SmoothField) :
    lower r (m : ℝ) hrm (realize m v) = realizeReal r v := by
  rw [← realizeReal_nat, lower_realizeReal]

theorem realizeReal_injective (r : ℝ) : Function.Injective (realizeReal r) := by
  intro u v h
  apply realize_injective 0
  apply Subtype.ext
  have hh := congrArg (fun z : Sobolev r => z.1) h
  simpa only [realizeReal_underlying, realize_underlying] using hh

theorem norm_realizeReal_sub_le (r s : ℝ) (hrs : r ≤ s) (u v : SmoothField) :
    ‖realizeReal r u - realizeReal r v‖ ≤ ‖realizeReal s u - realizeReal s v‖ := by
  simpa only [map_sub, lower_realizeReal] using
    lower_norm_le r s hrs (realizeReal s u - realizeReal s v)

theorem endpoint_error_le (r : ℝ) (m : ℕ) (hrm : r ≤ m)
    (y : Sobolev (m : ℝ)) (v : SmoothField) :
    ‖lower r (m : ℝ) hrm y - realizeReal r v‖ ≤ ‖y - realize m v‖ := by
  simpa only [map_sub, lower_realize] using
    lower_norm_le r (m : ℝ) hrm (y - realize m v)

/-- The full physical Navier--Stokes right-hand side, after actual spatial
differentiation and quotient realization at the stated real order. -/
def rhsReal (r ν : ℝ) (u f : SmoothField) : Sobolev r :=
  projection r (realizeReal r f) - ν • realizeReal r (laplacianField u) -
    projection r (realizeReal r (transportField u u))

@[simp] theorem rhsReal_nat (m : ℕ) (ν : ℝ) (u f : SmoothField) :
    rhsReal (m : ℝ) ν u f = PhysicalControlReachability.rhs m ν u f := by
  simp only [rhsReal, realizeReal_nat]
  rfl

theorem lower_rhsReal (r s : ℝ) (hrs : r ≤ s) (ν : ℝ) (u f : SmoothField) :
    lower r s hrs (rhsReal s ν u f) = rhsReal r ν u f := by
  change ((lower r s hrs).restrictScalars ℝ) (rhsReal s ν u f) = _
  simp only [rhsReal, map_sub, map_smul, ContinuousLinearMap.coe_restrictScalars',
    lower_projection, lower_realizeReal]

theorem lower_rhs (r : ℝ) (m : ℕ) (hrm : r ≤ m) (ν : ℝ) (u f : SmoothField) :
    lower r (m : ℝ) hrm (PhysicalControlReachability.rhs m ν u f) =
      rhsReal r ν u f := by rw [← rhsReal_nat, lower_rhsReal]

/-- A literal piecewise classical physical solution in a nonnegative real
Sobolev order, with physical forcing constrained before Leray projection. -/
structure Trajectory (r ν : ℝ) (E : Submodule ℝ SmoothField)
    (T : ℝ) (x y : Sobolev r) where
  order_nonneg : 0 ≤ r
  duration_nonneg : 0 ≤ T
  state : ℝ → SmoothField
  force : ℝ → SmoothField
  switches : Finset ℝ
  state_continuous : Continuous (fun t => realizeReal r (state t))
  force_measurable : StronglyMeasurable (fun t => realizeReal r (force t))
  force_continuous : ∀ t, t ∉ switches → ContinuousAt (fun q => realizeReal r (force q)) t
  force_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖realizeReal r (force t)‖ ≤ C
  force_mem : ∀ t, force t ∈ E
  state_divergence : ∀ t p, divergence (state t : Plane → Plane) p = 0
  equation : ∀ t ∈ Ioo 0 T, t ∉ switches →
    HasDerivAt (fun q => realizeReal r (state q)) (rhsReal r ν (state t) (force t)) t
  initial : realizeReal r (state 0) = x
  terminal : realizeReal r (state T) = y

/-- The same actual integer-order trajectory in any lower nonnegative real
order. In particular, fractional orders introduce no new PDE assumption. -/
def ofNat {r : ℝ} {m : ℕ} (hr : 0 ≤ r) (hrm : r ≤ m)
    {ν T : ℝ} {E : Submodule ℝ SmoothField} {x y : Sobolev (m : ℝ)}
    (w : PhysicalControlWords.Trajectory m ν E T x y) :
    Trajectory r ν E T (lower r (m : ℝ) hrm x) (lower r (m : ℝ) hrm y) where
  order_nonneg := hr
  duration_nonneg := w.duration_nonneg
  state := w.state
  force := w.force
  switches := w.switches
  state_continuous := by
    simpa only [Function.comp_def, lower_realize] using
      (lower r (m : ℝ) hrm).continuous.comp w.state_continuous
  force_measurable := by
    simpa only [Function.comp_def, lower_realize] using
      (lower r (m : ℝ) hrm).continuous.comp_stronglyMeasurable w.force_measurable
  force_continuous := by
    intro t ht
    simpa only [Function.comp_def, lower_realize] using
      (lower r (m : ℝ) hrm).continuous.continuousAt.comp (w.force_continuous t ht)
  force_bounded := by
    obtain ⟨C, hC, hb⟩ := w.force_bounded
    refine ⟨C, hC, fun t => ?_⟩
    have h := lower_norm_le r (m : ℝ) hrm (realize m (w.force t))
    rw [lower_realize] at h
    exact h.trans (hb t)
  force_mem := w.force_mem
  state_divergence := w.state_divergence
  equation := by
    intro t ht hs
    simpa only [lower_realize, lower_rhs] using
      lower_hasDerivAt r (m : ℝ) hrm (w.equation t ht hs)
  initial := by rw [← lower_realize r m hrm, w.initial]
  terminal := by rw [← lower_realize r m hrm, w.terminal]

@[simp] theorem ofNat_state {r : ℝ} {m : ℕ} (hr : 0 ≤ r) (hrm : r ≤ m)
    {ν T : ℝ} {E : Submodule ℝ SmoothField} {x y : Sobolev (m : ℝ)}
    (w : PhysicalControlWords.Trajectory m ν E T x y) : (ofNat hr hrm w).state = w.state := rfl

@[simp] theorem ofNat_force {r : ℝ} {m : ℕ} (hr : 0 ≤ r) (hrm : r ≤ m)
    {ν T : ℝ} {E : Submodule ℝ SmoothField} {x y : Sobolev (m : ℝ)}
    (w : PhysicalControlWords.Trajectory m ν E T x y) : (ofNat hr hrm w).force = w.force := rfl

@[simp] theorem ofNat_switches {r : ℝ} {m : ℕ} (hr : 0 ≤ r) (hrm : r ≤ m)
    {ν T : ℝ} {E : Submodule ℝ SmoothField} {x y : Sobolev (m : ℝ)}
    (w : PhysicalControlWords.Trajectory m ν E T x y) :
    (ofNat hr hrm w).switches = w.switches := rfl

/-- Natural orders recover the integer-order trajectory notion. -/
def toNat {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (w : Trajectory (m : ℝ) ν E T x y) :
    PhysicalControlWords.Trajectory m ν E T x y where
  duration_nonneg := w.duration_nonneg
  state := w.state
  force := w.force
  switches := w.switches
  state_continuous := by simpa only [realizeReal_nat] using w.state_continuous
  force_measurable := by simpa only [realizeReal_nat] using w.force_measurable
  force_continuous := by simpa only [realizeReal_nat] using w.force_continuous
  force_bounded := by simpa only [realizeReal_nat] using w.force_bounded
  force_mem := w.force_mem
  state_divergence := w.state_divergence
  equation := by simpa only [realizeReal_nat, rhsReal_nat] using w.equation
  initial := by simpa only [realizeReal_nat] using w.initial
  terminal := by simpa only [realizeReal_nat] using w.terminal

@[simp] theorem toNat_state {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (w : Trajectory (m : ℝ) ν E T x y) :
    (toNat w).state = w.state := rfl

@[simp] theorem toNat_force {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (w : Trajectory (m : ℝ) ν E T x y) :
    (toNat w).force = w.force := rfl

@[simp] theorem toNat_switches {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (w : Trajectory (m : ℝ) ν E T x y) :
    (toNat w).switches = w.switches := rfl

/-- The Sobolev order at which the standard endpoint-map properties
are used in the low-order controllability theorem. -/
def controlOrder (r : ℝ) : ℕ := max 4 (Nat.ceil r)

theorem four_le_controlOrder (r : ℝ) : 4 ≤ controlOrder r := le_max_left _ _

theorem le_controlOrder (r : ℝ) : r ≤ (controlOrder r : ℝ) :=
  (Nat.le_ceil r).trans (by exact_mod_cast (le_max_right 4 (Nat.ceil r)))

@[simp] theorem controlOrder_nat (m : ℕ) : controlOrder (m : ℝ) = max 4 m := by
  simp only [controlOrder, Nat.ceil_natCast]

end FlowAnalysis.RealOrderPhysicalTrajectories
