module
public import SingleControl.CalibrationSequence
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulseSubtractBalance
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Subtracting open passive preparations from a physical jump law -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 750000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

variable {dom : Domain Ω Γ} {Q : ι → ℝ → Scalar Ω}
  {L R : ι → ℝ → H Ω} {U : ℝ → H Ω} {d : ι → H Ω}
  {D : ℝ → X Ω →L[ℝ] ℝ} {t : ℝ} {u : ℝ → X Ω}
  {old moved incoming : ι → Scalar Ω}

def without (dom : Domain Ω Γ) (p : ι → Slot) (Q : ι → ℝ → Scalar Ω)
    (U : ℝ → H Ω) (t : ℝ) := U t - recover dom (active p Q t)

theorem passive_increment (dom : Domain Ω Γ) (hp : Packed T Δ p)
    (hs : ∀ i, PassiveFlux (p i) (Q i) (L i))
    (U : ℝ → H Ω) (ht : 0 ≤ t) (z : X Ω) :
    ⟪without dom p Q U t,val Ω z⟫_ℝ = ⟪val Ω z,U t⟫_ℝ +
      (∫ r in Ioc (0:ℝ) t, ⟪pulseField p L r,testGradient z⟫_ℝ) +
        ∑ i, if (p i).stop ≤ t then ⟪val Ω z,recover dom (Q i (p i).stop)⟫_ℝ else 0 := by
  have hl : SquareField p L := fun i => (hs i).square
  have hv (w : Scalar Ω) :
      ⟪potentialMap dom (curl Ω z),w⟫_ℝ = -⟪val Ω z,recover dom w⟫_ℝ := by
    rw [potential_pairing]
    change -⟪val Ω (reconstruction dom.curl_bijective (curl Ω z)),_⟫_ℝ = _
    rw [reconstruction_curl]
  have hr (i : ι) := (hs i).weak (hp.afterZero i) (gradient_graph dom z) ht
  have hi (P : Prop) [Decidable P] (v : ℝ) : (if P then -v else 0) = -(if P then v else 0) := by
    split <;> simp
  rw [real_inner_comm,without,inner_sub_right,hl.integral,active,map_sum,inner_sum]
  simp_rw [hr,hv,hi,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  abel

theorem without_zero (hp : Packed T Δ p) :
    without dom p Q U 0 = U 0 := by
  have h (i : ι) : (0:ℝ) ∉ (p i).window := fun h => (hp.afterZero i).not_gt h.1
  rw [without,active_off h,map_zero,sub_zero]

theorem jump_identity (dom : Domain Ω Γ)
    (he : ∀ i, d i = recover dom (moved i+incoming i) -
      recover dom (old i+Q i (p i).stop)) (z : X Ω) (t : ℝ) :
    (∑ i ∈ arrived (ends p) t, ⟪val Ω z,d i⟫_ℝ) +
      (∑ i, if (p i).stop ≤ t then ⟪val Ω z,recover dom (Q i (p i).stop)⟫_ℝ else 0) =
      ∑ i, if (p i).stop ≤ t then jumpPair dom old moved incoming (curl Ω z) i else 0 := by
  have hz : recover dom (curl Ω z) = val Ω z := by
    change val Ω (reconstruction dom.curl_bijective (curl Ω z)) = _
    rw [reconstruction_curl]
  rw [arrived,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ends
  split_ifs
  · rw [he,jumpPair,hz,real_inner_comm (val Ω z)]
    simp only [map_add,inner_add_right,inner_sub_right]
    abel
  rw [add_zero]

theorem subtract_pulses (dom : Domain Ω Γ) (hp : Packed T Δ p)
    (hs : ∀ i, PassiveFlux (p i) (Q i) (L i))
    (law : JumpLaw T u D U (ends p) d)
    (he : ∀ i, d i = recover dom (moved i+incoming i) -
      recover dom (old i+Q i (p i).stop)) (hr : SquareField p R) (z : X Ω)
    {b : ℝ → ℝ} (hb : Integrable b (time T))
    (h : ∀ᵐ r ∂time T, D r z + ⟪pulseField p L r,testGradient z⟫_ℝ =
      b r - ⟪pulseField p R r,testGradient z⟫_ℝ) :
    CoefficientLaw T (fun t => ⟪without dom p Q U t,val Ω z⟫_ℝ) b p R (testGradient z)
      (jumpPair dom old moved incoming (curl Ω z)) := by
  intro t ht
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hl : SquareField p L := fun i => (hs i).square
  have hi := ((hr.mem T).mono_measure hm).integrable (by norm_num)
  have hj := ((hl.mem T).mono_measure hm).integrable (by norm_num)
  have hd := ((eval_memLp z law.load).mono_measure hm).integrable (by norm_num)
  have hf := integral_congr_ae (ae_mono hm h)
  rw [integral_add hd (Integrable.inner_const hj _),integral_sub (hb.mono_measure hm)
    (Integrable.inner_const hi _),hr.integral] at hf
  dsimp only
  rw [passive_increment dom hp hs U ht.1 z,law.law t ht,
    intervalIntegral.integral_of_le ht.1,without_zero hp,real_inner_comm _ (U 0),
    Finset.sum_add_distrib,Finset.sum_neg_distrib,← jump_identity dom he]
  linear_combination hf

end SingleControl.Calibration
