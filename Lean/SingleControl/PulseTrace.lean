module

public import SingleControl.PulseDiagonal
public import SingleControl.PulseLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the scalar trace and the differential equation

Fubini on the time triangle first recovers the prescribed derivative at
the wall and then the trace itself. The second normal derivative is
identified by differentiating the integral twice in the interior.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Heat.Drift
open Set MeasureTheory Real Filter Topology

variable (P : Drift) {g b : ℝ → ℝ}

lemma time_integral (hg : Continuous g) {z : ℝ} (hz : 0 ≤ z)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    layer P.R g t z = ∫ v in (0:ℝ)..t, layer P.T g v z := by
  have h := P.regular z hz
  refine Eq.trans ?_ ((h.mulDensity hg).swap ht)
  rw [layer,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [intervalIntegral.integral_mul_const,
    P.intT hs.2 hz (h.slice hs.1.le hs.2.le ht.2)]

lemma space (hg : Continuous g) {z : ℝ} (hz : 0 < z)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (layer P.R g t) (layer P.Z g t z) z :=
  P.kernelR.space P.kernelZ hg (fun _ _ h => P.Rz h) ht hz

lemma pde (hg : Continuous g) {z : ℝ} (hz : 0 < z)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (layer P.Z g t) (layer P.T g t z - P.a t * layer P.Z g t z) z := by
  refine (P.kernelZ.space P.kernelY hg (fun _ _ h => P.Zz h) ht hz).congr_deriv ?_
  have hi := P.kernelZ.intLayer hg ht hz.le
  unfold layer
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (P.kernelT.intLayer hg ht hz.le) (hi.const_mul _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [T]
  ring

/-- A Volterra density is sufficient to recover the derivative of the wall value. -/
lemma derivative_trace (hg : Continuous g)
    (hb : Differentiable ℝ (deriv b)) (hc : Continuous (deriv (deriv b)))
    (hb0 : deriv b 0 = 0) (hsol : ∀ t ∈ Icc (0:ℝ) 1,
      tail 0 * g t + (∫ s in (0:ℝ)..t, P.D t s * g s) = deriv (deriv b) t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : layer P.T g t 0 = deriv b t := by
  have hswap := (P.singular.mulDensity hg).swap ht
  have hi := (hg.intervalIntegrable (μ := volume) 0 t).const_mul (tail 0)
  have hl : (∫ s in (0:ℝ)..t, ∫ v in s..t, P.D v s * g s) =
      layer P.T g t 0 - tail 0 * (∫ s in (0:ℝ)..t, g s) := by
    rw [layer,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      (P.kernelT.intLayer hg ht le_rfl) hi]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht.1]
    intro s hs
    dsimp only
    rw [intervalIntegral.integral_mul_const,P.intD hs.1 hs.2 ht.2,sub_mul]
  have hr : (∫ v in (0:ℝ)..t, ∫ s in (0:ℝ)..v, P.D v s * g s) =
      deriv b t - tail 0 * (∫ s in (0:ℝ)..t, g s) := by
    have he : (∫ v in (0:ℝ)..t, deriv (deriv b) v) = deriv b t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => (hb v).hasDerivAt) (hc.intervalIntegrable _ _),hb0,sub_zero]
    rw [← he,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) hi]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht.1]
    intro v hv
    exact eq_sub_of_add_eq (by rw [add_comm]; exact hsol v ⟨hv.1,hv.2.trans ht.2⟩)
  linarith only [hl,hswap,hr]

/-- Solve the trace equation for a smooth signal vanishing to second order at time zero. -/
theorem density (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (h0 : b 0 = 0) (h1 : deriv b 0 = 0) (h2 : deriv (deriv b) 0 = 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc (0:ℝ) 1, layer P.R g t 0 = b t := by
  obtain ⟨hd,hd'⟩ := contDiff_infty_iff_deriv.mp hb
  obtain ⟨hd2,hd2'⟩ := contDiff_infty_iff_deriv.mp hd'
  obtain ⟨g,hg,he⟩ := P.singular.solve_mul hd2'.continuous h2 tail_zero
  refine ⟨g,hg,fun t ht => ?_⟩
  rw [P.time_integral hg le_rfl ht]
  have hi : (∫ v in (0:ℝ)..t, deriv b v) = b t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => (hd v).hasDerivAt)
      (hd'.continuous.intervalIntegrable _ _),h0,sub_zero]
  refine Eq.trans (intervalIntegral.integral_congr ?_) hi
  rw [uIcc_of_le ht.1]
  exact fun v hv => P.derivative_trace hg hd2 hd2'.continuous h1 he ⟨hv.1,hv.2.trans ht.2⟩

end SingleControl.Pulse.Heat.Drift
