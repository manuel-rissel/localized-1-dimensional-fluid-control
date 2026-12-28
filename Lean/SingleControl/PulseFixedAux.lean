module

public import SingleControl.PulseVariationCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From fixed-grid solutions to auxiliary families
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C : ℝ}

variable {A : Set Plane} {Δ : ℝ}


theorem Flux.Bounds.enlarge {S ρ e : ℝ} {dom : Domain (interior A) Γ} {P Z : ℝ → (Scalar (interior A))}
    {Y : ℝ → (H (interior A))} (b : Flux.Bounds dom P Z Y ρ e S C)
    (hr : 0 ≤ ρ) (hs : 0 ≤ S) (hm : C ≤ M) :
    Flux.Bounds dom P Z Y ρ e S M := by
  refine ⟨b.valid,b.square,b.squareBound.trans ?_,b.first,b.firstBound.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
      (sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (by positivity)) hr) (sqrt_nonneg _)

namespace FixedMesh
variable {dom : Domain (interior A) Γ} {Z : ℝ → (Scalar (interior A))} {l : VelocityInterpolation (interior A) K}
  {B : V (interior A) T →L[ℝ] Load (interior A) T} {F G : Load (interior A) T} {u : V (interior A) T}
  (q : FixedMesh dom T Δ γ h β C p Z l G u)

include q

theorem to_weights {L : ℝ}
    (hs : ∑ i, h*(1+q.S i)^2 ≤ L) (hl : L ≤ M) (hc : C ≤ M) (hT : 0 ≤ T)
    (hg : T/γ ≤ M) : Weights h M M p q.S := by
  have hh := q.schedule.step
  refine ⟨hh,q.nn.trans hc,q.nonneg,fun i => (q.radius i).trans
    (mul_le_mul_of_nonneg_right hc hh.le),fun i => (q.mass i).trans
    (mul_le_mul_of_nonneg_right hc hh.le),(q.schedule.count hT).trans hg,?_⟩
  refine (Finset.sum_le_sum ?_).trans (hs.trans hl)
  exact fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (q.nonneg i) (le_add_of_nonneg_left zero_le_one) _) hh.le

/-- The uniform constants needed for compactness can be enlarged without
changing the auxiliary paths or the corrected integrated equation. -/
def toAuxiliary (hT : 0 ≤ T) (hc : C ≤ M) (hs : M*h ≤ 1)
    (hw : Weights h M M p q.S) {L : ℝ} (hv : ∀ t ∈ Icc 0 T, ‖recover dom (Z t)‖ ≤ L)
    (hr : rateCost dom K L * (T+‖(curl (interior A)).compLpL 2 (time T) u‖^2+‖G‖^2) ≤ M) :
    Auxiliary dom T Δ h M p Z where
  S := q.S
  P := q.P
  Y := q.Y
  W := q.W
  old := q.old
  moved := q.moved
  incoming := q.incoming
  packed := q.packed
  weights := hw
  small := hs
  measurable := q.measurable
  samples := q.samples
  driftBound := q.driftBound.mono (fun _ h => h.trans hc)
  residual := fun i => (q.residual i).enlarge (p i).pos.le (q.nonneg i) hc
  displacement := fun i => (q.displacement i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      q.schedule.step.le) (q.nonneg i))
  packet := fun i => (q.packet i).mono hc
  law := by
    intro w
    let z := reconstruction dom.curl_bijective w
    have hm : ∀ᵐ t ∂time T, ‖val (interior A) (u t)‖ ≤ L := by
      filter_upwards [q.represents,ae_restrict_mem measurableSet_Icc] with t ht ht'
      rw [ht]
      exact hv t ht'
    have hb := integral_rhs dom l u G hT hm q.dual w
    refine ⟨fun t => rhs l 1 u G t z,testGradient z,hb.1,hb.2.trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg w)),turned z,?_⟩
    have he := q.equation z
    rw [show curl (interior A) z = w from curl_reconstruction dom.curl_bijective _] at he
    exact he

theorem equation_aux (hT : 0 ≤ T) (hc : C ≤ M) (hs : M*h ≤ 1)
    (hw : Weights h M M p q.S) {L : ℝ} (hv : ∀ t ∈ Icc 0 T, ‖recover dom (Z t)‖ ≤ L)
    (hr : rateCost dom K L * (T+‖(curl (interior A)).compLpL 2 (time T) u‖^2+‖G‖^2) ≤ M) :
    (q.toAuxiliary hT hc hs hw hv hr).Equation l (recover dom (Z 0)) u G :=
  ⟨q.represents,rfl,q.equation⟩

end FixedMesh
end SingleControl.Pulse.Cartesian
