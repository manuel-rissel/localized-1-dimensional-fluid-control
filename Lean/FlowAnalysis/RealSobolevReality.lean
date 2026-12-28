module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSmoothSobolev
public import FlowAnalysis.TorusReal

@[expose] public section

/-!
# Actual almost-everywhere reality of the closed real Sobolev spaces

Conjugation is shown to be an isometry of the genuine torus L2 functions.
Its fixed-point set is therefore closed.  Smooth physical realizations are
real almost everywhere, and continuity of the actual H^m-to-L2 inclusion
passes this property to the closure defining RealSmoothSobolev.Space m.

Thus membership in that closed real space supplies actual almost-everywhere
real values, not only real scalar coefficients in an abstract completion.
-/

noncomputable section

namespace FlowAnalysis.RealSobolevReality

open MeasureTheory TorusFourier TorusSobolev TorusReal RealSmoothSobolev
open CoreTransportSobolev TorusSmooth SobolevLens LocalTorusForcing
open scoped ComplexConjugate ENNReal

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem scalar_star_sub (u v : ScalarL2) : star (u - v) = star u - star v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (u - v), Lp.coeFn_star u, Lp.coeFn_star v,
    Lp.coeFn_sub u v, Lp.coeFn_sub (star u) (star v)] with x h0 hu hv hsub hdiff
  simp only [Pi.star_apply, Pi.sub_apply] at h0 hu hv hsub hdiff
  rw [h0, hdiff, hu, hv, hsub, star_sub]

/-- The norm equality is proved using the actual Bochner integrals of squares. -/
theorem scalar_star_norm (u : ScalarL2) : ‖star u‖ = ‖u‖ := by
  have he : ‖star u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [scalar_norm_sq_integral, scalar_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star u] with x hx
    simp only [hx, Pi.star_apply, norm_star]
  nlinarith [norm_nonneg (star u), norm_nonneg u]

theorem conjugate_sub (u v : TorusL2) :
    conjugate (u - v) = conjugate u - conjugate v := by
  ext1 i
  exact scalar_star_sub (u i) (v i)

theorem conjugate_norm (u : TorusL2) : ‖conjugate u‖ = ‖u‖ := by
  have he : ‖conjugate u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun r : ℝ => r ^ 2) (scalar_star_norm (u i))
  nlinarith [norm_nonneg (conjugate u), norm_nonneg u]

theorem conjugate_isometry : Isometry conjugate := by
  apply isometry_iff_dist_eq.mpr
  intro u v
  rw [dist_eq_norm, ← conjugate_sub, conjugate_norm, dist_eq_norm]

theorem conjugate_continuous : Continuous conjugate := conjugate_isometry.continuous

set_option synthInstance.maxHeartbeats 100000 in
theorem isClosed_isReal : IsClosed {u : TorusL2 | IsReal u} := by
  simpa only [isReal_iff_conjugate, id_eq] using
    (isClosed_eq conjugate_continuous continuous_id)

/-- The smooth dense domain already denotes actual real physical fields. -/
theorem realize_isReal (m : ℕ) (v : SmoothField) : IsReal (realize m v).1 := by
  apply ofContinuous_isReal
  intro x i
  obtain ⟨p, rfl⟩ := toTorus_surjective x
  fin_cases i
  · change conj (((v : Plane → Plane) p).1 : ℂ) = _
    exact Complex.conj_ofReal _
  · change conj (((v : Plane → Plane) p).2 : ℂ) = _
    exact Complex.conj_ofReal _

/-- Actual L2 values of the closure are real almost everywhere. -/
theorem space_isReal (m : ℕ) (v : Space m) : IsReal (ambient m v).1 := by
  refine (ofSmooth_dense m).induction_on v ?_ ?_
  · have hc : Continuous (fun u : Space m => (ambient m u).1) :=
      (TorusSobolev.inclusion (m : ℝ) (Nat.cast_nonneg m)).continuous.comp
        (ambient m).continuous
    exact isClosed_isReal.preimage hc
  · intro u
    exact realize_isReal m u

theorem space_fourier_reality (m : ℕ) (v : Space m) (k : FourierLeray.Frequency)
    (i : Fin 2) :
    conj (fourier (ambient m v).1 (-k) i) = fourier (ambient m v).1 k i :=
  (isReal_iff_fourier _).mp (space_isReal m v) k i

end FlowAnalysis.RealSobolevReality
