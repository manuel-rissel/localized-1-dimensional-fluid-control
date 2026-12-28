module
public import Boundary.ForceConstant
public import Boundary.ReferenceBound
public import Boundary.IntervalForce
public import Boundary.ForcedDifference

/-!
# Comparison on a shrinking final interval

Compare the forced motion from y on the final interval of length d with
the unforced motion from x. The coefficient uses the reference datum x
and the upper bound T for the length. The force enters the error through
its squared norm integrated over the actual final interval.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

variable {Ω Γ : Set Plane} {d T ν C K : ℝ} {x y : X Ω} {F : ℝ → H Ω} {Z : ℝ → ℝ}

/-- A single constant for every length d between 0 and T. -/
def shortBound (h : Domain Ω Γ) (ν T : ℝ) (x : X Ω) (K C : ℝ) : ℝ :=
  let B := referenceBound h ν T (val Ω x) K * (‖val Ω‖^2 + 1)
  max B C + ‖(reconstruction h.curl_bijective).toContinuousLinearMap‖^2 * (B/ν)

private theorem initial_error (x y : X Ω) {W : ℝ} (hW : 0 ≤ W) :
    ‖val Ω y - val Ω x‖^2 + W ≤ (‖val Ω‖^2 + 1) * (‖y-x‖^2 + W) := by
  rw [← (val Ω).map_sub]
  have hi := pow_le_pow_left₀ (norm_nonneg _) ((val Ω).le_opNorm (y-x)) 2
  rw [mul_pow] at hi
  linarith only [hi,sq_nonneg ‖y-x‖,mul_nonneg (sq_nonneg ‖val Ω‖) hW]

set_option maxHeartbeats 800000 in
theorem EnergyVelocity.short_difference
    (a : EnergyVelocity Ω ν d (val Ω y) (fun t => F (T-d+t)))
    (b : EnergyVelocity Ω ν d (val Ω x) (fun _ => 0))
    (h : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 < ν)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) (hd : 0 ≤ d) (hdT : d ≤ T)
    (hC : 0 ≤ C) (hZ : MemLp Z 2 (volume.restrict (Ioo 0 d)))
    (hZ' : (∫ t in Ioo 0 d, (Z t)^2) ≤ C) :
    Free.Difference (Ioo 0 d) (shortBound h ν T x K C)
      (‖y-x‖^2 + ∫ t in T-d..T, ‖F t‖^2) (a.w-b.w) Z := by
  have hW : 0 ≤ ∫ t in T-d..T, ‖F t‖^2 :=
    intervalIntegral.integral_nonneg (sub_le_self _ hd) (fun _ _ => sq_nonneg _)
  have hR := (referenceBound_pos h ν T (val Ω x) K).le
  refine a.general_difference b hd hν Ioo_subset_Icc_self ?_ h.curl_bijective hZ hC
    (mul_nonneg hR (by positivity : 0 ≤ ‖val Ω‖^2 + 1)) (add_nonneg (sq_nonneg _) hW) hZ'
  intro t ht
  have hp := a.forced_stability b h l hν (Free.shift_force hf hd hdT) (memLp_const _) t ht
  simp only [sub_zero,Free.shift_work hf hd hdT] at hp
  rw [mul_assoc (referenceBound h ν T (val Ω x) K)]
  exact hp.trans (mul_le_mul (b.unforced_bound h hν K hd hdT t ht)
    (initial_error x y hW) (add_nonneg (sq_nonneg _) hW) hR)

end LocalizedBoundary
