module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.CanonicalLinearizedProjection
public import FlowAnalysis.SobolevMultiplication

@[expose] public section

/-!
# Same-order estimates for the canonical localized pressure correction

The potential gradient is P Y - Y in every actual Fourier Sobolev space,
so its norm is at most twice the norm of Y.  Multiplication by the fixed
smooth background curl is bounded at the same order, uniformly on compact
time sets.  The resulting force estimate has a constant chosen before the
raw state and raw control.  No estimate for the potential is assumed.
-/

noncomputable section

namespace FlowAnalysis.LinearizedProjectionBounds

open Set Periodization PeriodicStationarity GlobalVectorCalculus
open CoreTransportSobolev TorusSobolev MixedLinearity SobolevMultiplication
open CanonicalLinearizedProjection

abbrev Plane := ℝ × ℝ

def quarterTurnCLM : Plane →L[ℝ] Plane :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem quarterTurnCLM_apply (x : Plane) : quarterTurnCLM x = quarterTurn x := rfl

def correctionMatrix (U : Family) (t : ℝ) (x : Plane) : Plane →L[ℝ] Plane :=
  planarCurl (U.value t) x • quarterTurnCLM

theorem correctionMatrix_joint_smooth (U : Family) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (correctionMatrix U)) :=
  (curl_joint_smooth U).smul contDiff_const

theorem correctionMatrix_periodic (U : Family) (t : ℝ) (x : Plane) (n : Lattice) :
    correctionMatrix U t (x + shift 1 n) = correctionMatrix U t x := by
  simp only [correctionMatrix, planarCurl_periodic (U.periodic t)]

def gradientSobolev (Y : Family) (m : ℕ) (t : ℝ) : Sobolev (m : ℝ) :=
  planarSobolev m (planarGradient (potential Y t))
    (planarGradient_contDiff (potential_smooth Y t))
    (planarGradient_periodic (potential_periodic Y t))

theorem gradientSobolev_eq_sub (Y : Family) (m : ℕ) (t : ℝ) :
    gradientSobolev Y m t =
      planarSobolev m (state Y t) (state_smooth Y t) (state_periodic Y t) -
        planarSobolev m (Y.value t) (Y.slice_smooth t) (Y.periodic t) := by
  have h : planarSobolev m (state Y t) (state_smooth Y t) (state_periodic Y t) =
      planarSobolev m (Y.value t) (Y.slice_smooth t) (Y.periodic t) +
        gradientSobolev Y m t :=
    planarSobolev_add m (Y.value t) (planarGradient (potential Y t))
      (Y.slice_smooth t) (planarGradient_contDiff (potential_smooth Y t))
      (Y.periodic t) (planarGradient_periodic (potential_periodic Y t))
  rw [h]
  abel

theorem gradientSobolev_norm_le (Y : Family) (m : ℕ) (t : ℝ) :
    ‖gradientSobolev Y m t‖ ≤
      2 * ‖planarSobolev m (Y.value t) (Y.slice_smooth t) (Y.periodic t)‖ := by
  rw [gradientSobolev_eq_sub]
  exact (norm_sub_le _ _).trans (by linarith [state_norm_le Y m t])

theorem force_sobolev_eq (U Y H : Family) (m : ℕ) (t : ℝ) :
    planarSobolev m (force U Y H t) (force_smooth U Y H t) (force_periodic U Y H t) =
      planarSobolev m (H.value t) (H.slice_smooth t) (H.periodic t) +
        multiplySobolev (correctionMatrix U) (correctionMatrix_joint_smooth U)
          (correctionMatrix_periodic U) m t (planarGradient (potential Y t))
          (planarGradient_contDiff (potential_smooth Y t))
          (planarGradient_periodic (potential_periodic Y t)) := by
  exact planarSobolev_add m (H.value t)
    (fun x => correctionMatrix U t x (planarGradient (potential Y t) x))
    (H.slice_smooth t)
    (multiplication_contDiff (correctionMatrix U) (correctionMatrix_joint_smooth U)
      t _ (planarGradient_contDiff (potential_smooth Y t)))
    (H.periodic t)
    (multiplication_periodic (correctionMatrix U) (correctionMatrix_periodic U) t _
      (planarGradient_periodic (potential_periodic Y t)))

/-- No derivative of the raw state occurs on the right.  The constant is
selected before both raw families as well as the time. -/
theorem exists_uniform_force_bound (U : Family) (S : Set ℝ) (hS : IsCompact S) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y H : Family) (t : ℝ), t ∈ S →
      ‖planarSobolev m (force U Y H t) (force_smooth U Y H t) (force_periodic U Y H t)‖ ≤
        ‖planarSobolev m (H.value t) (H.slice_smooth t) (H.periodic t)‖ +
          C * ‖planarSobolev m (Y.value t) (Y.slice_smooth t) (Y.periodic t)‖ := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_multiplication_bound
    (correctionMatrix U) (correctionMatrix_joint_smooth U)
    (correctionMatrix_periodic U) S hS m
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro Y H t ht
  have hm := hb t ht (planarGradient (potential Y t))
    (planarGradient_contDiff (potential_smooth Y t))
    (planarGradient_periodic (potential_periodic Y t))
  rw [force_sobolev_eq]
  calc
    _ ≤ ‖planarSobolev m (H.value t) (H.slice_smooth t) (H.periodic t)‖ +
        C * ‖gradientSobolev Y m t‖ :=
      (norm_add_le _ _).trans (add_le_add_right hm _)
    _ ≤ ‖planarSobolev m (H.value t) (H.slice_smooth t) (H.periodic t)‖ +
        C * (2 * ‖planarSobolev m (Y.value t) (Y.slice_smooth t) (Y.periodic t)‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (gradientSobolev_norm_le Y m t) hC) _
    _ = _ := by ring

end FlowAnalysis.LinearizedProjectionBounds
