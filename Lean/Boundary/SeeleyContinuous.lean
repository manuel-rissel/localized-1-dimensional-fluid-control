module
public import Boundary.SeeleyData
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform summability of the reflected functions

One power of the scale accompanies each normal derivative. At every
order the weights are absolutely summable and have sum one. Consequently
the reflected series takes the prescribed value on the dividing line.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary.Seeley
open Spatial

theorem scale_neg (n : ℕ) : scale n < 0 :=
  sub_neg.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _))

variable {a : ℕ → ℝ} {S : Set (Plane → ℝ)} {f : Plane → ℝ}

theorem Weights.series (ha : Weights a) (hr : Regular S) (hf : f ∈ S)
    (k : ℕ) (x : Plane) :
    Summable (fun n => a n * (scale n)^k * f (scale n * x.1,x.2)) := by
  obtain ⟨M,hM⟩ := hr.bound _ hf
  apply Summable.of_norm_bounded ((ha k).summable.norm.mul_right M)
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

theorem Weights.continuous (ha : Weights a) (hr : Regular S) (hf : f ∈ S)
    (k : ℕ) : Continuous (extend a k f) := by
  obtain ⟨M,hM⟩ := hr.bound _ hf
  have hc : Continuous fun x : Plane =>
      ∑' n, a n * (scale n)^k * f (scale n * x.1,x.2) := by
    apply continuous_tsum _ ((ha k).summable.norm.mul_right M)
    · intro n x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · intro n
      exact continuous_const.mul ((hr.cont _ hf).comp
        ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  apply (hr.cont _ hf).if_le hc continuous_fst continuous_const
  rintro ⟨t,y⟩ (h : t = 0)
  subst t
  simpa only [mul_zero,one_mul] using ((ha k).mul_right (f (0,y))).tsum_eq.symm

end LocalizedBoundary.Seeley
