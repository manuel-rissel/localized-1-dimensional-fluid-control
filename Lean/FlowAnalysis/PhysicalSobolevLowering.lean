module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSobolevScale
public import FlowAnalysis.PhysicalControlWords

@[expose] public section

/-!
# Lowering the order of actual physical controlled trajectories

The ambient Sobolev inclusion keeps exactly the same torus L2 function and
is a contraction, by monotonicity of the actual Fourier weights. It agrees
with the constructed inclusion on the closed real subspaces.
Projection, actual physical derivatives, nonlinear transport and the full
Navier--Stokes right-hand side commute with this inclusion.

Consequently a genuine physical arc or trajectory at a higher integer order
is a genuine solution at every lower integer order. Its physical state,
physical force, duration and switching times are retained literally. No new
solution theorem or compatibility premise is used.
-/

noncomputable section

namespace FlowAnalysis.PhysicalSobolevLowering

open Set RealSmoothSobolev TorusSobolev TorusFourier CoreTransportSobolev
open PhysicalControlReachability PhysicalControlWords PhysicalQuadratic ViscousProfiles

attribute [local irreducible] TorusSobolev.HasOrder

/-- The inclusion changes the regularity certificate, not the L2 function. -/
def lowerLinear (s t : ℝ) (hst : s ≤ t) : Sobolev t →ₗ[ℂ] Sobolev s :=
  Submodule.inclusion (show subspace t ≤ subspace s from fun _ hu =>
    SobolevScale.hasOrder_mono hst hu)

@[simp] theorem lowerLinear_underlying (s t : ℝ) (hst : s ≤ t) (u : Sobolev t) :
    (lowerLinear s t hst u).1 = u.1 :=
  Submodule.coe_inclusion (show subspace t ≤ subspace s from fun _ hu =>
    SobolevScale.hasOrder_mono hst hu) u

theorem lowerLinear_norm_le (s t : ℝ) (hst : s ≤ t) (u : Sobolev t) :
    ‖lowerLinear s t hst u‖ ≤ ‖u‖ := by
  change ‖weighted s (lowerLinear s t hst u)‖ ≤ ‖weighted t u‖
  apply SobolevScale.fourierL2_norm_le
  intro k
  rw [weighted_apply, weighted_apply, lowerLinear_underlying,
    SobolevScale.weighted_coefficient_norm, SobolevScale.weighted_coefficient_norm]
  exact mul_le_mul_of_nonneg_right (SobolevScale.sobolevWeight_mono hst k) (norm_nonneg _)

/-- A contraction between the genuine ambient Fourier Sobolev spaces. -/
def lower (s t : ℝ) (hst : s ≤ t) : Sobolev t →L[ℂ] Sobolev s :=
  (lowerLinear s t hst).mkContinuous 1
    (fun u => by simpa only [one_mul] using lowerLinear_norm_le s t hst u)

@[simp] theorem lower_underlying (s t : ℝ) (hst : s ≤ t) (u : Sobolev t) :
    (lower s t hst u).1 = u.1 := lowerLinear_underlying s t hst u

theorem lower_norm_le (s t : ℝ) (hst : s ≤ t) (u : Sobolev t) :
    ‖lower s t hst u‖ ≤ ‖u‖ := lowerLinear_norm_le s t hst u

theorem lower_injective (s t : ℝ) (hst : s ≤ t) :
    Function.Injective (lower s t hst) := by
  intro u v h
  apply Subtype.ext
  have hv := congrArg (fun z : Sobolev s => z.1) h
  simpa only [lower_underlying] using hv

@[simp] theorem lower_refl (s : ℝ) (u : Sobolev s) : lower s s le_rfl u = u :=
  Subtype.ext (lower_underlying _ _ _ _)

theorem lower_comp (r s t : ℝ) (hrs : r ≤ s) (hst : s ≤ t) (u : Sobolev t) :
    lower r s hrs (lower s t hst u) = lower r t (hrs.trans hst) u := by
  apply Subtype.ext
  simp only [lower_underlying]

theorem lower_projection (s t : ℝ) (hst : s ≤ t) (u : Sobolev t) :
    lower s t hst (projection t u) = projection s (lower s t hst u) := by
  apply Subtype.ext
  simp only [lower_underlying, projection_underlying]

theorem lower_hasDerivAt (s t : ℝ) (hst : s ≤ t) {u : ℝ → Sobolev t}
    {udot : Sobolev t} {q : ℝ} (hu : HasDerivAt u udot q) :
    HasDerivAt (fun z => lower s t hst (u z)) (lower s t hst udot) q :=
  ((lower s t hst).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q hu

/-- The integer-order version has no implicit change of endpoints. -/
def lowerNat (m n : ℕ) (hmn : m ≤ n) : Sobolev (n : ℝ) →L[ℂ] Sobolev (m : ℝ) :=
  lower (m : ℝ) (n : ℝ) (by exact_mod_cast hmn)

@[simp] theorem lowerNat_underlying (m n : ℕ) (hmn : m ≤ n)
    (u : Sobolev (n : ℝ)) : (lowerNat m n hmn u).1 = u.1 :=
  lower_underlying _ _ _ u

theorem lowerNat_norm_le (m n : ℕ) (hmn : m ≤ n) (u : Sobolev (n : ℝ)) :
    ‖lowerNat m n hmn u‖ ≤ ‖u‖ := lower_norm_le _ _ _ u

theorem realize_underlying (m : ℕ) (v : SmoothField) :
    (realize m v).1 = TorusSmooth.vectorL2
      (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v)) :=
  SmoothSobolev.ofSmoothVector_underlying m
    (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v))

@[simp] theorem lowerNat_realize (m n : ℕ) (hmn : m ≤ n) (v : SmoothField) :
    lowerNat m n hmn (realize n v) = realize m v := by
  apply Subtype.ext
  simp only [lowerNat_underlying, realize_underlying]

/-- Agreement with the original extension-based real Sobolev inclusion. -/
theorem lowerNat_realSpace (m n : ℕ) (hmn : m ≤ n) (v : Space n) :
    lowerNat m n hmn (v : Sobolev (n : ℝ)) =
      (RealSobolevScale.lower m n hmn v : Sobolev (m : ℝ)) := by
  apply Subtype.ext
  exact (congrArg (fun f => f v) (RealSobolevScale.toL2_lower m n hmn)).symm

theorem lowerNat_projection (m n : ℕ) (hmn : m ≤ n) (u : Sobolev (n : ℝ)) :
    lowerNat m n hmn (projection (n : ℝ) u) =
      projection (m : ℝ) (lowerNat m n hmn u) := lower_projection _ _ _ u

theorem lowerNat_viscousSobolev (m n : ℕ) (hmn : m ≤ n) (u : SmoothField) :
    lowerNat m n hmn (viscousSobolev n u (smooth u) (periodic u)) =
      viscousSobolev m u (smooth u) (periodic u) := by
  apply Subtype.ext
  rw [lowerNat_underlying]
  rfl

theorem lowerNat_projectedTransport (m n : ℕ) (hmn : m ≤ n) (u v : SmoothField) :
    lowerNat m n hmn
      (projectedTransport n u v (smooth u) (smooth v) (periodic u) (periodic v)) =
      projectedTransport m u v (smooth u) (smooth v) (periodic u) (periodic v) := by
  let w : SmoothField := ⟨PhysicalStress.transport u v,
    transport_contDiff (smooth u) (smooth v), transport_periodic (periodic u) (periodic v)⟩
  change lowerNat m n hmn (projection (n : ℝ) (realize n w)) =
    projection (m : ℝ) (realize m w)
  rw [lowerNat_projection, lowerNat_realize]

theorem lowerNat_selfConvection (m n : ℕ) (hmn : m ≤ n) (u : SmoothField) :
    lowerNat m n hmn (selfConvection n u (smooth u) (periodic u)) =
      selfConvection m u (smooth u) (periodic u) :=
  lowerNat_projectedTransport m n hmn u u

/-- Every term of the actual physical equation is the same L2 function. -/
theorem lowerNat_rhs (m n : ℕ) (hmn : m ≤ n) (ν : ℝ) (u f : SmoothField) :
    lowerNat m n hmn (rhs n ν u f) = rhs m ν u f := by
  change ((lowerNat m n hmn).restrictScalars ℝ) (rhs n ν u f) = _
  simp only [rhs, map_sub, map_smul, ContinuousLinearMap.coe_restrictScalars',
    lowerNat_projection, lowerNat_realize, lowerNat_viscousSobolev, lowerNat_selfConvection]

theorem norm_realize_sub_le (m n : ℕ) (hmn : m ≤ n) (u v : SmoothField) :
    ‖realize m u - realize m v‖ ≤ ‖realize n u - realize n v‖ := by
  simpa only [map_sub, lowerNat_realize] using
    lowerNat_norm_le m n hmn (realize n u - realize n v)

theorem endpoint_error_le (m n : ℕ) (hmn : m ≤ n)
    (y : Sobolev (n : ℝ)) (v : SmoothField) :
    ‖lowerNat m n hmn y - realize m v‖ ≤ ‖y - realize n v‖ := by
  simpa only [map_sub, lowerNat_realize] using
    lowerNat_norm_le m n hmn (y - realize n v)

/-- The same actual solution piece, in a lower normed phase space. -/
def arc {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (n : ℝ)} (a : Arc n ν E T x y) :
    Arc m ν E T (lowerNat m n hmn x) (lowerNat m n hmn y) where
  duration_nonneg := a.duration_nonneg
  state := a.state
  force := a.force
  state_continuous := by
    simpa only [Function.comp_def, lowerNat_realize] using
      (lowerNat m n hmn).continuous.comp_continuousOn a.state_continuous
  force_continuous := by
    simpa only [Function.comp_def, lowerNat_realize] using
      (lowerNat m n hmn).continuous.comp_continuousOn a.force_continuous
  state_divergence := a.state_divergence
  force_mem := a.force_mem
  equation := by
    intro t ht
    have h := ((lowerNat m n hmn).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (a.equation t ht)
    simpa only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def,
      lowerNat_realize, lowerNat_rhs] using h
  initial := by rw [← lowerNat_realize m n hmn, a.initial]
  terminal := by rw [← lowerNat_realize m n hmn, a.terminal]

@[simp] theorem arc_state {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ}
    {E : Submodule ℝ SmoothField} {x y : Sobolev (n : ℝ)} (a : Arc n ν E T x y) :
    (arc hmn a).state = a.state := rfl

@[simp] theorem arc_force {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ}
    {E : Submodule ℝ SmoothField} {x y : Sobolev (n : ℝ)} (a : Arc n ν E T x y) :
    (arc hmn a).force = a.force := rfl

theorem reaches {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (n : ℝ)} (h : Reaches n ν E T x y) :
    Reaches m ν E T (lowerNat m n hmn x) (lowerNat m n hmn y) := by
  induction h with
  | refl => exact Reaches.refl _
  | appendArc _ ha ih => exact Reaches.appendArc ih ⟨arc hmn ha.some⟩

/-- Lowering retains the literal state, force and switches. Thus the
chosen bounded measurable actuator coefficients still reconstruct the force. -/
def trajectory {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (n : ℝ)} (w : Trajectory n ν E T x y) :
    Trajectory m ν E T (lowerNat m n hmn x) (lowerNat m n hmn y) where
  duration_nonneg := w.duration_nonneg
  state := w.state
  force := w.force
  switches := w.switches
  state_continuous := by
    simpa only [Function.comp_def, lowerNat_realize] using
      (lowerNat m n hmn).continuous.comp w.state_continuous
  force_measurable := by
    simpa only [Function.comp_def, lowerNat_realize] using
      (lowerNat m n hmn).continuous.comp_stronglyMeasurable w.force_measurable
  force_continuous := by
    intro t ht
    simpa only [Function.comp_def, lowerNat_realize] using
      (lowerNat m n hmn).continuous.continuousAt.comp (w.force_continuous t ht)
  force_bounded := by
    obtain ⟨C, hC, hb⟩ := w.force_bounded
    refine ⟨C, hC, fun t => ?_⟩
    have h := lowerNat_norm_le m n hmn (realize n (w.force t))
    rw [lowerNat_realize] at h
    exact h.trans (hb t)
  force_mem := w.force_mem
  state_divergence := w.state_divergence
  equation := by
    intro t ht hs
    have h := ((lowerNat m n hmn).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (w.equation t ht hs)
    simpa only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def,
      lowerNat_realize, lowerNat_rhs] using h
  initial := by rw [← lowerNat_realize m n hmn, w.initial]
  terminal := by rw [← lowerNat_realize m n hmn, w.terminal]

@[simp] theorem trajectory_state {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ}
    {E : Submodule ℝ SmoothField} {x y : Sobolev (n : ℝ)} (w : Trajectory n ν E T x y) :
    (trajectory hmn w).state = w.state := rfl

@[simp] theorem trajectory_force {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ}
    {E : Submodule ℝ SmoothField} {x y : Sobolev (n : ℝ)} (w : Trajectory n ν E T x y) :
    (trajectory hmn w).force = w.force := rfl

@[simp] theorem trajectory_switches {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ}
    {E : Submodule ℝ SmoothField} {x y : Sobolev (n : ℝ)} (w : Trajectory n ν E T x y) :
    (trajectory hmn w).switches = w.switches := rfl

end FlowAnalysis.PhysicalSobolevLowering
