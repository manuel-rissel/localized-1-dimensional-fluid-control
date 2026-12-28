module
public import SingleControl.InjectSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates for a finite train of ages -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


def train (b : Fin n → ℝ → ℝ) (c : Fin n → ℝ) (t : ℝ) := ∑ j, c j * b j t

theorem train_smooth (hb : ∀ j, ContDiff ℝ ∞ (b j)) (c : Fin n → ℝ) :
    ContDiff ℝ ∞ (train b c) := by
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (hb j)

theorem train_derivative (hb : ∀ j, ContDiff ℝ ∞ (b j)) (c : Fin n → ℝ) (t : ℝ) :
    deriv (train b c) t = train (fun j => deriv (b j)) c t := by
  have h (j) : HasDerivAt (fun x => c j*b j x) (c j * deriv (b j) t) t :=
    ((hb j).differentiable (by simp) t).hasDerivAt.const_mul _
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)).deriv

theorem train_support (hs : ∀ j, tsupport (b j) ⊆ Ioo 0 1) (c : Fin n → ℝ) :
    tsupport (train b c) ⊆ Ioo 0 1 := by
  refine Subset.trans (b := ⋃ j, tsupport (b j)) ?_ (iUnion_subset hs)
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro t ht
  by_contra he
  apply ht
  unfold train
  apply Finset.sum_eq_zero
  intro j _
  rw [image_eq_zero_of_notMem_tsupport (f := b j) (fun hj => he (mem_iUnion_of_mem j hj)),mul_zero]

theorem train_bound (hb : ∀ j, Continuous (b j)) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : Fin n → ℝ, ‖c‖ ≤ A → ∀ t ∈ Icc (0:ℝ) 1, |train b c t| ≤ B := by
  have hc : Continuous (fun p : (Fin n → ℝ) × ℝ => train b p.1 p.2) := by
    unfold train
    exact continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp continuous_fst).mul ((hb j).comp continuous_snd))
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : Fin n → ℝ) A).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro c hc t ht
  rw [← Real.norm_eq_abs]
  exact (hB (c,t) ⟨by simpa [Metric.mem_closedBall] using hc,ht⟩).trans (le_max_right _ _)

theorem train_pulses (hb : ∀ j, ContDiff ℝ ∞ (b j))
    (hs : ∀ j, tsupport (b j) ⊆ Ioo 0 1) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r > 0, ∀ c : Fin n → ℝ, ‖c‖ ≤ A →
      Pulse r B (signal r (train b c)) (signalSlope r (train b c)) := by
  obtain ⟨C,hC,hc⟩ := train_bound (fun j => (hb j).continuous) A
  obtain ⟨K,_,hk⟩ := train_bound (fun j => (smooth_deriv (hb j)).continuous) A
  have hB := hC.trans (le_max_left C K)
  refine ⟨max C K,hB,fun r hr c h => signal_pulse hr (train_smooth hb c)
    (train_support hs c) hB (fun t ht => ?_)⟩
  rw [train_derivative hb]
  exact ⟨(hc c h t ht).trans (le_max_left _ _),(hk c h t ht).trans (le_max_right _ _)⟩

theorem train_continuous (r t : ℝ) (b : Fin n → ℝ → ℝ) :
    Continuous fun c => signal r (train b c) t := by
  unfold signal train
  fun_prop

end SingleControl.Injection
