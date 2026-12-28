module
public import SingleControl.InjectTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One spatial rearrangement for every input and coefficient vector -/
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


theorem rec_bound (dom : Domain Ω Γ) (x : Scalar Ω) :
    ‖val Ω (reconstruction dom.curl_bijective x)‖ ≤ factor dom * ‖x‖ := by
  rw [factor,mul_assoc]
  exact ((val Ω).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((reconstruction dom.curl_bijective).toContinuousLinearMap.le_opNorm x) (norm_nonneg (val Ω)))

variable {U : Set (Plane → Plane)}

theorem motion_bound (dom : Domain Ω Γ) {f : Plane → Plane} (hf : MeasurePreserving f μ μ)
    {y z : Scalar Ω} (x : Scalar Ω)
    (he : ‖val Ω (reconstruction dom.curl_bijective (Grid.rearrange hf y-z))‖ < ε) :
    ‖val Ω (reconstruction dom.curl_bijective (Grid.rearrange hf x-z))‖ <
      factor dom * ‖x-y‖ + ε := by
  have h : Grid.rearrange hf x-z = Grid.rearrange hf (x-y)+(Grid.rearrange hf y-z) := by
    rw [map_sub]
    abel
  rw [h,map_add,map_add]
  apply (norm_add_le _ _).trans_lt
  apply add_lt_add_of_le_of_lt _ he
  refine (rec_bound dom _).trans (mul_le_mul_of_nonneg_left ?_ (factor_nonneg dom))
  exact ((Grid.rearrange hf).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Grid.transfer_norm _ _))

/-- Approximate the compact family of linear heat outputs only. The
contraction estimate then admits arbitrary errors from the nonlinear
and control-realization steps. -/
theorem Selector.motion (s : Selector μ A B w h (columns q)) (dom : Domain Ω Γ)
    (hi : id ∈ U) (hm : ∀ f ∈ U, ∀ g ∈ U, f ∘ g ∈ U)
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Grid.Tiling μ U ε))
    (R : ℝ) (he : 0 < ε) :
    ∃ f ∈ U, ∃ hf : MeasurePreserving f μ μ, ∀ v : Fin (n+1) → ℝ, ‖v‖ ≤ R →
      ∀ y : Scalar Ω, (⇑y =ᵐ[μ] combine w v) → ∀ x : Scalar Ω,
      ‖val Ω (reconstruction dom.curl_bijective (Grid.rearrange hf x-y))‖ <
        factor dom * ‖x-weighted q (command Ω A h q v)‖ + ε := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hc := (weighted_continuous q).comp (command_continuous A h q)
  have hk := (isCompact_closedBall (0 : Fin (n+1) → ℝ) R).image hc
  obtain ⟨f,hf,hp,hx⟩ := Grid.average_motion dom s.kernel hi hm ha hk he
  refine ⟨f,hf,hp,?_⟩
  intro v hv y hy x
  have ht := hx (weighted q (command Ω A h q v))
    ⟨v,by simpa [Metric.mem_closedBall] using hv,rfl⟩ y
  exact motion_bound dom hp x (ht ((hy.trans (s.exact_average v).symm).trans
    (s.kernel.formula _)))

end SingleControl.Injection
