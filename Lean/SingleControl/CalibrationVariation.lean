module
public import SingleControl.CalibrationGrid
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulseUniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Total variation for nonzero-mean pulses and displaced vorticities -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 750000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

namespace Grid
variable {dom : Domain Ω Γ} {Z : ℝ → (Scalar Ω)} {l : VelocityInterpolation Ω K}
  {G : Load Ω T} {u : V Ω T}
  (q : Grid dom T Δ γ h β C p Z l G u)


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


def impulse (t : ℝ) (z : X Ω) : ℝ :=
  ∑ i, (-(∫ r in Ioc (0:ℝ) t ∩ Flux.times (p i).stop (p i).r,
      ⟪q.R i r,testGradient z⟫_ℝ) +
    if (p i).stop ≤ t then jumpPair dom q.old q.moved q.incoming (curl Ω z) i else 0)

theorem tested :
    Tested l (q.U 0) u q.U G q.impulse := by
  intro t ht z
  rw [real_inner_comm,real_inner_comm (q.U 0) _,
    intervalIntegral.integral_of_le ht.1]
  exact q.equation z t ht

theorem flux_mass (hw : Weights h M M p q.S) :
    ∑ i, (∫ r in Flux.times (p i).stop (p i).r, ‖q.R i r‖) ≤ 2*C^2*(3*M) := by
  refine (Finset.sum_le_sum (fun i _ => q.first i)).trans ?_
  simp only [mul_assoc]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hw.sum_one_peak (show 0 ≤ 2*C^2 by positivity)

omit q in
def cost (dom : Domain Ω Γ) (C M : ℝ) (w : Scalar Ω) :=
  M*‖w‖ + (2*C^2*(3*M)*‖recover dom w‖ + jumpCost dom M M C C w)

omit q in
theorem cost_nonneg (dom : Domain Ω Γ) (hc : 0 ≤ C) (hm : 0 ≤ M) (w : Scalar Ω) :
    0 ≤ cost dom C M w := by unfold cost jumpCost; positivity

theorem variation (hT : 0 ≤ T) (hw : Weights h M M p q.S)
    {L : ℝ} (hv : ∀ t ∈ Icc 0 T, ‖q.U t‖ ≤ L)
    (hr : rateCost dom K L * (T+‖(curl Ω).compLpL 2 (time T) u‖^2+‖G‖^2) ≤ M)
    (w : Scalar Ω) :
    Variation T (cost dom C M w) (fun t => ⟪q.U t,recover dom w⟫_ℝ) := by
  let z := reconstruction dom.curl_bijective w
  have hm : ∀ᵐ t ∂time T, ‖val Ω (u t)‖ ≤ L := by
    filter_upwards [q.agrees,ae_restrict_mem measurableSet_Icc] with t ht ht'
    rw [ht]
    exact hv t ht'
  have hb := integral_rhs dom l u G hT hm q.dual w
  have he := q.equation z
  rw [show curl Ω z = w from curl_reconstruction dom.curl_bijective _] at he
  have ha := CoefficientLaw.variation he q.packed hb.1
    (hb.2.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg w)))
    q.square.integrable (q.flux_mass hw) (hw.sum_jump q.nn q.nn q.displacement q.packet w)
  rw [testGradient_norm] at ha
  exact ha

end Grid

end SingleControl.Calibration
