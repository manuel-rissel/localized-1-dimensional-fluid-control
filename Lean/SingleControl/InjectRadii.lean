module
public import SingleControl.InjectShift
public import SingleControl.InjectCumulative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Choosing one set of separated times and spatial tests -/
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


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


theorem scale_parameters (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ K > 0, ∃ δ ∈ Ioo (0:ℝ) 1, M/K ≤ ε^2 ∧ M*(K*δ) ≤ ε^2 := by
  obtain ⟨K,hK,h₁⟩ := choose_large hM (pow_pos he 2)
  obtain ⟨N,hN,h₂⟩ := choose_large (mul_nonneg hM hK.le) (pow_pos he 2)
  refine ⟨K,hK,min (1/2) (1/N),⟨by positivity,
    (min_le_left _ _).trans_lt (by norm_num)⟩,h₁,?_⟩
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hM hK.le)).trans
    (by simpa [div_eq_mul_inv] using h₂)

theorem radii (n : ℕ) (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ K > 0, ∃ s : Fin (n+1) → ℝ, (∀ i, s i ∈ Ioc (0:ℝ) 1) ∧
      ∀ i j, (i ≤ j → M*(s j/(K*s i)) ≤ ε^2) ∧
        (j < i → M*(K*s i/s j) ≤ ε^2) := by
  obtain ⟨K,hK,δ,hδ,hh,h⟩ := scale_parameters hM he
  have hp := hδ.1
  have hu := hδ.2.le
  refine ⟨K,hK,fun i => δ^i.val,
    fun i => ⟨pow_pos hp _,pow_le_one₀ hp.le hu⟩,fun i j => ⟨?_,?_⟩⟩
  · intro hij
    rw [div_eq_mul_one_div M K] at hh
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hM) hh
    rw [div_le_div_iff₀ (by positivity) hK,one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hu hij) hK.le
  · intro hij
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hM) h
    rw [div_le_iff₀ (by positivity),mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hu hij) hK.le

def probes (f : Plane → ℝ) (s : Fin (n+1) → ℝ) (K r : ℝ)
    (i : Fin (n+1)) (x : Plane) :=
  if i = 0 then 1 else nearWall f (K*s i*r) x

theorem probe_tests (hf : ContDiff ℝ ∞ f) (s : Fin (n+1) → ℝ) (K r : ℝ) :
    Tests (probes f s K r) 1 := by
  refine ⟨by simp [probes],?_,?_⟩
  · intro i
    unfold probes
    by_cases hi : i = 0
    · simp only [hi,ite_true]; exact measurable_const
    · simp only [hi,ite_false]; exact (near_smooth hf _).continuous.measurable
  · intro i x
    unfold probes
    split
    · exact (abs_one : |(1:ℝ)| = 1).le
    exact window_bound _

end SingleControl.Injection
