module
public import SingleControl.InjectHamilton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Adding the constant mode to any finite list of target generators -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {w h : Fin (n+1) → Plane → ℝ} {q : Fin (n+1) → Scalar Ω} {v : Fin (n+1) → ℝ}


def augment (Ω : Set Plane) (A : ℝ) (w : Fin (n+1) → Plane → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun c := Fin.cons (∑ i, c i * rowMean (volume.restrict Ω) A (w i.succ)) c
  map_add' u v := by
    funext i
    cases i using Fin.cases with
    | zero => simp [add_mul,Finset.sum_add_distrib]
    | succ => simp
  map_smul' c v := by
    funext i
    cases i using Fin.cases with
    | zero => simp [mul_assoc,Finset.mul_sum]
    | succ => simp

theorem augment_combine (w : Fin (n+1) → Plane → ℝ) (c : Fin n → ℝ) (x : Plane) :
    combine (centeredRows μ A 1 w) (augment Ω A w c) x = ∑ i, c i * w i.succ x := by
  rw [combine,Fin.sum_univ_succ]
  simp [centeredRows,augment,mul_sub,Finset.sum_sub_distrib]

theorem constant_row (dom : Domain Ω Γ) (n : ℕ) :
    ∃ w : Fin (n+1) → Plane → ℝ, Centered μ (volume.real Ω) w := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hp : 0 < volume.real Ω := ENNReal.toReal_pos
    (dom.isOpen.measure_pos volume dom.nonempty).ne' dom.bounded.measure_lt_top.ne
  refine ⟨fun i _ => if i = 0 then 1 else 0,hp,by simp,fun _ => integrable_const _,?_⟩
  intro i
  by_cases hi : i = 0 <;> simp [hi,measureReal_restrict_apply]

theorem bounded_rows (dom : Domain Ω Γ)
    {u : Fin n → Plane → ℝ} (hu : ∀ i, ContinuousOn (u i) (closure Ω)) :
    ∃ g : Fin (n+1) → Plane → ℝ, (∃ M, Tests g M) ∧
      ∀ i : Fin n, g i.succ =ᵐ[μ] u i := by
  classical
  let b (i : Fin n) := Ω.piecewise (u i) 0
  have h : ContinuousOn (fun x => fun i => u i x) (closure Ω) :=
    continuousOn_pi.mpr hu
  obtain ⟨M,hM⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn h
  refine ⟨Fin.cons (fun _ => 1) b,⟨max 1 M,by simp,?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Fin.cons_succ]
      exact ((hu i).mono subset_closure).measurable_piecewise
        continuous_zero.continuousOn dom.isOpen.measurableSet
  · intro i x
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      by_cases hx : x ∈ Ω
      · rw [Fin.cons_succ,show b i x = u i x from Set.piecewise_eq_of_mem _ _ _ hx,
          ← Real.norm_eq_abs]
        exact (norm_le_pi_norm (fun j => u j x) i).trans ((hM x (subset_closure hx)).trans
          (le_max_right _ _))
      · simp [b,hx]
  · intro i
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
    simp [b,hx]

end SingleControl.Injection
