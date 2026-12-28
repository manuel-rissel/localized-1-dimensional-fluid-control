module

public import SingleControl.PulseReconstruction
import Mathlib.Tactic.Ring

/-!
# The sign of a packet in the velocity equation

The Dirichlet inverse applied to the classical Laplacian of a vanishing
test is the test itself. This identifies velocity pairings with the
negative vorticity moments, also for nonsmooth packet values.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {L δ : ℝ} {A E Γ : Set Plane} {f : Frame L} {ξ : Plane → ℝ}

namespace Tube
variable (T : Tube f A E δ)

def laplaceTest (hξ : ContDiff ℝ 2 ξ) : Scalar (interior A) :=
  scalar T.compact (laplace_continuous hξ).continuousOn

theorem inverse_test (dom : Domain (interior A) Γ) (hξ : ContDiff ℝ 2 ξ)
    (hz : ∀ x ∈ frontier A, ξ x = 0) :
    potentialMap dom (T.laplaceTest hξ) = scalar T.compact hξ.continuous.continuousOn := by
  apply ext_inner_right ℝ
  intro v
  refine (testSpace_dense dom.isOpen).induction_on
    (p := fun v => ⟪potentialMap dom (T.laplaceTest hξ),v⟫_ℝ =
      ⟪scalar T.compact hξ.continuous.continuousOn,v⟫_ℝ) v
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro a
  have ha := representative_represents a
  obtain ⟨φ,hφ,hv⟩ := T.stream_exists dom ha.1 ha.2.2.2.symm
  change ⟪potentialMap dom (T.laplaceTest hξ),a.val⟫_ℝ =
    ⟪scalar T.compact hξ.continuous.continuousOn,a.val⟫_ℝ
  rw [potential_pairing,real_inner_comm,← potential_pairing,T.potential_identify dom hφ hv,
    L2.inner_def,L2.inner_def]
  have he : (∫ x in interior A, φ x * laplace ξ x) = ∫ x in interior A, ξ x * laplace φ x := by
    rw [← neg_inj,← green T.compact hφ.regular hξ hφ.zero,← green T.compact hξ hφ.regular hz]
    exact integral_congr_ae (Eventually.of_forall fun x => by unfold gradPair; ring)
  refine Eq.trans (integral_congr_ae ?_) (he.trans (integral_congr_ae ?_))
  · filter_upwards [scalar_ae T.compact hφ.regular.continuous.continuousOn,
      scalar_ae T.compact (laplace_continuous hξ).continuousOn] with x hx hy
    rw [laplaceTest,hx,hy,Real.inner_apply,mul_comm]
  · filter_upwards [scalar_ae T.compact hξ.continuous.continuousOn,ha.2.2.2,
      ae_restrict_mem dom.isOpen.measurableSet] with x hx hy hΩ
    rw [hx,hφ.source x hΩ,hy,Real.inner_apply,mul_comm]

theorem packet_sign (dom : Domain (interior A) Γ) (hξ : ContDiff ℝ 2 ξ)
    (hz : ∀ x ∈ frontier A, ξ x = 0) {P : Scalar (interior A)} {p : Plane → ℝ}
    (hp : ⇑P =ᵐ[volume.restrict (interior A)] p) :
    ⟪recover dom P,recover dom (T.laplaceTest hξ)⟫_ℝ = -(∫ x in interior A, p x * ξ x) := by
  rw [real_inner_comm,← neg_eq_iff_eq_neg,← potential_pairing,T.inverse_test dom hξ hz,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalar_ae T.compact hξ.continuous.continuousOn,hp] with x hx hP
  rw [hx,hP,Real.inner_apply,mul_comm]

end Tube
end SingleControl.Pulse.Cartesian
