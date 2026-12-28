module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AutonomousVorticityCompatibility
public import FlowAnalysis.FlowSobolevGenerator
public import FlowAnalysis.StrongOperatorDerivative

@[expose] public section

/-!
# The genuine Eulerian derivative of the constructed vorticity trajectory

The input trajectory is the actual Peano--Baker evolution at every Sobolev
order.  The proved one-derivative transport generator and the strong-operator
product rule differentiate its inverse characteristic pullback.  The group
law gives generator commutation by uniqueness of derivatives, without a
formal differentiation of an unspecified flow.

On the return interval [-1,0], the bounded clock is locally the identity.
The resulting H^m derivative is exactly minus advection minus the full
vorticity coupling.  The smooth spatial representatives therefore have
the same true Sobolev derivative, with no joint space--time smoothness
hypothesis on a selected solution.
-/

noncomputable section

namespace FlowAnalysis.AutonomousVorticityDerivative

open Set Filter RealSmoothSobolev RealSobolevScale
open AutonomousVorticityEvolution AutonomousVorticityCompatibility
open FlowSobolevGroup FlowSobolevGenerator BoundedIdentityClock
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem clock_hasDerivAt_return {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt clock 1 t := by
  apply (hasDerivAt_id t).congr_of_eventuallyEq
  have hi : t ∈ Ioo (-2 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [isOpen_Ioo.mem_nhds hi] with s hs
  exact clock_eq_self ⟨hs.1.le, hs.2.le⟩

/-- The generator commutes with the actual autonomous group, with the
necessary one-derivative loss displayed in its type. -/
theorem generator_transport (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (s : ℝ) (v : Space (m + 1)) :
    generator (background U) m (transport U hdiv (m + 1) s v) =
      transport U hdiv m s (generator (background U) m v) := by
  have hd := pullback_hasDerivAt (background U) hdiv m
    (transport U hdiv (m + 1) s v) 0
  have hb := pullback_hasDerivAt (background U) hdiv m v 0
  simp only [pullback_zero (background U) hdiv m, ContinuousLinearMap.id_apply] at hd hb
  have he : (fun r => pullback (background U) hdiv m r
      (lower m (m + 1) (Nat.le_succ m) (transport U hdiv (m + 1) s v))) =
      fun r => transport U hdiv m s
        (pullback (background U) hdiv m r (lower m (m + 1) (Nat.le_succ m) v)) := by
    funext r
    rw [transport_lower_apply]
    have hcomm : (pullback (background U) hdiv m r).comp
        (pullback (background U) hdiv m s) =
        (pullback (background U) hdiv m s).comp (pullback (background U) hdiv m r) := by
      rw [← pullback_add (background U) hdiv m r s,
        ← pullback_add (background U) hdiv m s r, add_comm r s]
    exact DFunLike.congr_fun hcomm (lower m (m + 1) (Nat.le_succ m) v)
  rw [he] at hd
  exact hd.unique ((transport U hdiv m s).hasFDerivAt.comp_hasDerivAt 0 hb)

theorem inverse_clock_orbit_hasDerivAt (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (v : Space (m + 1)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt (fun s => transport U hdiv m (-(clock s))
      (lower m (m + 1) (Nat.le_succ m) v))
      (-transport U hdiv m (-t) (generator (background U) m v)) t := by
  have h := (pullback_hasDerivAt (background U) hdiv m v (-(clock t))).scomp t
    (clock_hasDerivAt_return ht).fun_neg
  simpa only [Function.comp_def, neg_one_smul, clock_eq_self_return ht, transport] using h

theorem inverse_clock_bound (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0) (m : ℕ) :
    ∃ C : ℝ, ∀ t, ‖transport U hdiv m (-(clock t))‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := exists_compact_opNorm_bound (background U) hdiv m
    (Icc (-3 : ℝ) 3) isCompact_Icc
  refine ⟨C, fun t => hC _ ?_⟩
  have ht := clock_mem_Icc t
  constructor <;> linarith [ht.1, ht.2]

/-- The actual Eulerian H^m derivative follows from the constructed high-order
trajectory, rather than from an assumed Eulerian time-regularity property. -/
theorem eulerian_hasDerivAt (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (c : Plane) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt (eulerian U hdiv m (ofSmooth m w) c)
      (-generator (background U) m (eulerian U hdiv (m + 1) (ofSmooth (m + 1) w) c t) -
        LinearizedVorticityCoupling.operator U m
          (RealBiotSavart.sameOrder m (eulerian U hdiv m (ofSmooth m w) c t) + constant m c)) t := by
  have ht' : t ∈ Icc (-2 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfixed := inverse_clock_orbit_hasDerivAt U hdiv m
    (lagrangian U hdiv (m + 1) (ofSmooth (m + 1) w) c t) ht
  rw [lagrangian_lower, lower_ofSmooth] at hfixed
  obtain ⟨C, hC⟩ := inverse_clock_bound U hdiv m
  have h := StrongOperatorDerivative.hasDerivAt_apply
    (fun s => transport U hdiv m (-(clock s)))
    (fun v => (continuous_pullback (background U) hdiv m v).comp clock_contDiff.continuous.neg)
    C hC (lagrangian_hasDerivAt U hdiv m (ofSmooth m w) c ht') hfixed
  have hgen : transport U hdiv m (-t)
      (generator (background U) m (lagrangian U hdiv (m + 1) (ofSmooth (m + 1) w) c t)) =
      generator (background U) m (eulerian U hdiv (m + 1) (ofSmooth (m + 1) w) c t) := by
    rw [eulerian, clock_eq_self_return ht, generator_transport]
  have hcancel (v : Space m) : transport U hdiv m (-t) (transport U hdiv m t v) = v :=
    DFunLike.congr_fun (pullback_neg_left (background U) hdiv m t) v
  have he : transport U hdiv m (-t) (lagrangian U hdiv m (ofSmooth m w) c t) =
      eulerian U hdiv m (ofSmooth m w) c t := by
    rw [eulerian, clock_eq_self_return ht]
  change HasDerivAt (eulerian U hdiv m (ofSmooth m w) c)
    (-transport U hdiv m (-t)
      (generator (background U) m (lagrangian U hdiv (m + 1) (ofSmooth (m + 1) w) c t)) +
      transport U hdiv m (-(clock t))
        (-transport U hdiv m t (LinearizedVorticityCoupling.operator U m
          (RealBiotSavart.sameOrder m
            (transport U hdiv m (-t) (lagrangian U hdiv m (ofSmooth m w) c t)) +
              constant m c)))) t at h
  rw [clock_eq_self_return ht, ContinuousLinearMap.map_neg (transport U hdiv m (-t)),
    hcancel, hgen, he] at h
  simpa only [sub_eq_add_neg] using h

/-- A genuine smooth physical representative of the constructed Eulerian derivative. -/
def smoothRhs (U ω : SmoothField) (c : Plane) : SmoothField :=
  -smoothGenerator (background U) ω -
    LinearizedVorticityCoupling.smoothOperator U (RealBiotSavart.smoothOperator ω + constantField c)

theorem smoothRhs_apply (U ω : SmoothField) (c x : Plane) :
    (smoothRhs U ω c : Plane → Plane) x =
      -PhysicalStress.transport (U : Plane → Plane) (ω : Plane → Plane) x -
        (LinearizedVorticity.scalarTransport
          (fun y => (RealBiotSavart.smoothOperator ω : Plane → Plane) y + c)
          (GlobalVectorCalculus.planarCurl (U : Plane → Plane)) x, 0) := rfl

/-- The smooth spatial representatives have the proved derivative in every
actual Sobolev order. Joint physical smoothness is not an assumption. -/
theorem eulerianField_hasDerivAt (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (c : Plane) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt (fun s => ofSmooth m (eulerianField U w hdiv c s))
      (ofSmooth m (smoothRhs U (eulerianField U w hdiv c t) c)) t := by
  have h := eulerian_hasDerivAt U w hdiv m c ht
  have he : (fun s => ofSmooth m (eulerianField U w hdiv c s)) =
      eulerian U hdiv m (ofSmooth m w) c := funext fun s => ofSmooth_eulerianField U w hdiv c s m
  rw [he]
  simpa only [smoothRhs, map_sub, map_neg,
    ← generator_ofSmooth (background U) m (eulerianField U w hdiv c t),
    map_add, ← LinearizedVorticityCoupling.operator_ofSmooth,
    ← RealBiotSavart.sameOrder_ofSmooth, ← constant_apply,
    ofSmooth_eulerianField] using h

/-- Expanded form retaining the already defined completed-space coupling
and Biot--Savart operators for direct composition in the velocity equation. -/
theorem eulerianField_hasDerivAt_explicit (U w : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (c : Plane) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt (fun s => ofSmooth m (eulerianField U w hdiv c s))
      (-ofSmooth m (smoothGenerator (background U) (eulerianField U w hdiv c t)) -
        LinearizedVorticityCoupling.operator U m
          (RealBiotSavart.sameOrder m (ofSmooth m (eulerianField U w hdiv c t)) +
            constant m c)) t := by
  simpa only [smoothRhs, map_sub, map_neg, map_add,
    ← LinearizedVorticityCoupling.operator_ofSmooth,
    ← RealBiotSavart.sameOrder_ofSmooth, ← constant_apply] using
      eulerianField_hasDerivAt U w hdiv m c ht

end FlowAnalysis.AutonomousVorticityDerivative
