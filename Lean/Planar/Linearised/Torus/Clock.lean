module

public import Planar.Linearised.Torus.Path

/-! # A smooth periodic change of time on a closed interval

The cosine clock takes values in the prescribed interval on the whole
real line. Thus composing with it requires no smooth extension of the
velocity in time. Its inverse need only be continuous. We first construct
a primitive in physical time and then differentiate in the smooth clock
variable. This gives the ODE up to both endpoints of the interval.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Clock

open Set

def σ (S r : ℝ) : ℝ := S * (1 - Real.cos r) / 2

def inv (S t : ℝ) : ℝ := Real.arccos (1 - 2 * t / S)

theorem smooth (S : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (σ S) := by
  unfold σ
  fun_prop

theorem periodic (S : ℝ) : Function.Periodic (σ S) (2 * Real.pi) := by
  intro r
  simp only [σ, Real.cos_add_two_pi]

theorem deriv_periodic (S : ℝ) : Function.Periodic (deriv (σ S)) (2 * Real.pi) := by
  intro r
  rw [← deriv_comp_add_const, show (fun u => σ S (u + 2 * Real.pi)) = σ S from
    funext (periodic S)]

theorem mem {S : ℝ} (hS : 0 ≤ S) (r : ℝ) : σ S r ∈ Icc 0 S := by
  unfold σ
  refine ⟨div_nonneg (mul_nonneg hS (sub_nonneg.mpr (Real.cos_le_one r))) (by norm_num), ?_⟩
  have h : 1 - Real.cos r ≤ 2 := by linarith [Real.neg_one_le_cos r]
  linarith [mul_le_mul_of_nonneg_left h hS]

theorem continuous_inv (S : ℝ) : Continuous (inv S) := by
  unfold inv
  exact (continuous_const.sub ((continuous_const.mul continuous_id).div_const S)).arccos

theorem inv_mem (S t : ℝ) : inv S t ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem right_inv {S t : ℝ} (ht : t ∈ Icc 0 S) : σ S (inv S t) = t := by
  rcases (ht.1.trans ht.2).eq_or_lt with hS | hS
  · have ht0 := le_antisymm (ht.2.trans hS.ge) ht.1
    simp [σ, ← hS, ht0]
  have h₁ : -1 ≤ 1 - 2 * t / S := by
    have h : 2 * t / S ≤ 2 := (div_le_iff₀ hS).mpr (by linarith [ht.2])
    linarith
  have h₂ : 1 - 2 * t / S ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) ht.1) hS.le)
  unfold σ inv
  rw [Real.cos_arccos h₁ h₂]
  field_simp
  ring

theorem left_inv {S r : ℝ} (hS : 0 < S) (hr : r ∈ Icc 0 Real.pi) :
    inv S (σ S r) = r := by
  have he : 1 - 2 * σ S r / S = Real.cos r := by
    unfold σ
    field_simp
    ring
  unfold inv
  rw [he, Real.arccos_cos hr.1 hr.2]

/-- A solution for the rescaled field gives a solution in physical time.
In particular this holds where the derivative of the clock vanishes. -/
theorem transfer {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℝ → E → E} {z : ℝ → E}
    (hW : ContinuousOn (Function.uncurry W) (Icc 0 S ×ˢ univ))
    (hz : ∀ r, HasDerivAt z (deriv (σ S) r • W (σ S r) (z r)) r)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun t => z (inv S t)) (W t (z (inv S t))) (Icc 0 S) t := by
  have hS := ht.1.trans ht.2
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun r => (hz r).continuousAt
  -- The first argument in the integrand is clamped to the given time interval.
  let f := fun u => W (σ S (inv S u)) (z (inv S u))
  have hf : Continuous f := hW.comp_continuous
    (((smooth S).continuous.comp (continuous_inv S)).prodMk (hc.comp (continuous_inv S)))
    (fun u => ⟨mem hS _, mem_univ _⟩)
  let F := fun u => z 0 + ∫ v in (0 : ℝ)..u, f v
  have hF (u : ℝ) : HasDerivAt F (f u) u :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add _
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF u).continuousAt
  have he (r : ℝ) (hr : r ∈ Icc 0 Real.pi) : z r = F (σ S r) := by
    refine eq_of_has_deriv_right_eq (g := F ∘ σ S)
      (fun x _ => (hz x).hasDerivWithinAt) ?_ hc.continuousOn
      (hFc.comp (smooth S).continuous).continuousOn ?_ r hr
    · intro x hx
      have hd := (hF (σ S x)).scomp x (((smooth S).differentiable (by simp) x).hasDerivAt)
      have heq : deriv (σ S) x • f (σ S x) = deriv (σ S) x • W (σ S x) (z x) := by
        rcases hS.eq_or_lt with h0 | hp
        · have he0 : σ S = fun _ => 0 := by
            funext u
            simp [σ, ← h0]
          simp [he0]
        · simp only [f, left_inv hp (Ico_subset_Icc_self hx)]
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    · simp [Function.comp_apply, F, σ]
  have hident (u : ℝ) (hu : u ∈ Icc 0 S) : z (inv S u) = F u := by
    rw [he _ (inv_mem _ _), right_inv hu]
  have hh : HasDerivAt F (W t (z (inv S t))) t := by
    simpa only [f, right_inv ht] using hF t
  exact hh.hasDerivWithinAt.congr hident (hident t ht)

end Planar.Linearised.Periodic.Clock
