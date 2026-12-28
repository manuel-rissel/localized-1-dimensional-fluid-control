module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Explicit small-parameter bounds from scalar energy inequalities

The high-energy estimate is a genuine Riccati comparison with an explicit
positive parameter threshold on the fixed interval [0,1]. The low-energy
estimate gives a uniform norm error from a squared-energy envelope, so no
derivative of a norm at its zeros is assumed. Parameter substitution yields
both linear and square-root rates and actual uniform norm convergence.

All energy inequalities and solution/envelope regularity are visible
hypotheses. This module does not establish the Sobolev commutator estimates,
Navier--Stokes solution existence, or the concrete PDE singular limit.
In particular it never treats differential transport as a bounded operator
from H^m to itself.
-/

noncomputable section

namespace FlowAnalysis.ScaledEstimates

open Set Filter
open scoped Topology

/-- The precise one-sided slope bound used by Mathlib's comparison
principle: the right lower limit of the slopes is at most d, expressed
without an extended-real liminf. Actual right derivatives imply it. -/
def RightSlopeBound (y d : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ r, d t < r →
    ∃ᶠ s in 𝓝[>] t, slope y t s < r

theorem rightSlopeBound_of_hasDerivWithinAt {y d : ℝ → ℝ}
    (hd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y (d t) (Ici t) t) :
    RightSlopeBound y d :=
  fun t ht _r hr => (hd t ht).liminf_right_slope_le hr

theorem rightSlopeBound_of_hasDerivAt {y d : ℝ → ℝ}
    (hd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt y (d t) t) :
    RightSlopeBound y d :=
  rightSlopeBound_of_hasDerivWithinAt (fun t ht => (hd t ht).hasDerivWithinAt)

def highBarrier (y₀ A G t : ℝ) : ℝ :=
  (y₀ + 2 * G + 1) * Real.exp ((A + 1) * t)

def highBound (y₀ A G : ℝ) : ℝ := highBarrier y₀ A G 1

def parameterThreshold (y₀ A C G : ℝ) : ℝ :=
  1 / (2 * (C + 1) * highBound y₀ A G)

theorem highBarrier_pos {y₀ G : ℝ} (hy₀ : 0 ≤ y₀) (hG : 0 ≤ G) (A t : ℝ) :
    0 < highBarrier y₀ A G t := by
  unfold highBarrier
  positivity

theorem highBound_pos {y₀ G : ℝ} (hy₀ : 0 ≤ y₀) (hG : 0 ≤ G) (A : ℝ) :
    0 < highBound y₀ A G := highBarrier_pos hy₀ hG A 1

theorem highBarrier_hasDerivAt (y₀ A G t : ℝ) :
    HasDerivAt (highBarrier y₀ A G) ((A + 1) * highBarrier y₀ A G t) t := by
  have h := (((hasDerivAt_id t).const_mul (A + 1)).exp).const_mul (y₀ + 2 * G + 1)
  convert h using 1
  · rfl
  · dsimp only [highBarrier, id_eq]
    ring

theorem highBarrier_le_bound {y₀ A G t : ℝ} (hy₀ : 0 ≤ y₀) (hA : 0 ≤ A)
    (hG : 0 ≤ G) (ht : t ≤ 1) : highBarrier y₀ A G t ≤ highBound y₀ A G := by
  unfold highBarrier highBound
  apply mul_le_mul_of_nonneg_left
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by linarith))
  · positivity

theorem twice_forcing_lt_highBarrier {y₀ A G t : ℝ} (hy₀ : 0 ≤ y₀)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (ht : 0 ≤ t) : 2 * G < highBarrier y₀ A G t := by
  have hexp : 1 ≤ Real.exp ((A + 1) * t) := Real.one_le_exp_iff.mpr (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ y₀ + 2 * G + 1 by positivity)
  unfold highBarrier
  nlinarith

theorem parameterThreshold_pos {y₀ C G : ℝ} (hy₀ : 0 ≤ y₀) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (A : ℝ) : 0 < parameterThreshold y₀ A C G := by
  unfold parameterThreshold
  exact div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (by linarith))
    (highBound_pos hy₀ hG A))

/-- The explicit positive threshold makes the quadratic feedback coefficient
small enough at the entire proposed high-energy bound. -/
theorem parameterThreshold_small {y₀ A C G δ : ℝ}
    (hy₀ : 0 ≤ y₀) (hC : 0 ≤ C) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hsmall : δ ≤ parameterThreshold y₀ A C G) :
    δ * C * highBound y₀ A G ≤ 1 / 2 := by
  have hM := highBound_pos hy₀ hG A
  have hd : 0 < 2 * (C + 1) * highBound y₀ A G := by positivity
  have hs : δ * (2 * (C + 1) * highBound y₀ A G) ≤ 1 :=
    (le_div_iff₀ hd).mp hsmall
  have hc : δ * C * highBound y₀ A G ≤ δ * (C + 1) * highBound y₀ A G := by
    apply mul_le_mul_of_nonneg_right _ hM.le
    exact mul_le_mul_of_nonneg_left (by linarith) hδ
  nlinarith

theorem parameterThreshold_le_one {y₀ A C G : ℝ}
    (hy₀ : 0 ≤ y₀) (hA : 0 ≤ A) (hC : 0 ≤ C) (hG : 0 ≤ G) :
    parameterThreshold y₀ A C G ≤ 1 := by
  have hexp : 1 ≤ Real.exp (A + 1) := Real.one_le_exp_iff.mpr (by linarith)
  have hM : 1 ≤ highBound y₀ A G := by
    unfold highBound highBarrier
    simp only [mul_one]
    nlinarith
  have hd : 0 < 2 * (C + 1) * highBound y₀ A G := by
    have hpos := highBound_pos hy₀ hG A
    positivity
  unfold parameterThreshold
  apply (div_le_iff₀ hd).mpr
  nlinarith

/-- A closed Riccati bootstrap, obtained by a strict supersolution at every
possible contact point. No a priori bound on the unknown curve is supplied. -/
theorem riccati_le_highBarrier {y d : ℝ → ℝ} {y₀ A C G δ : ℝ}
    (hy : ContinuousOn y (Icc (0 : ℝ) 1)) (hd : RightSlopeBound y d)
    (hy₀ : 0 ≤ y₀) (hA : 0 ≤ A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hstart : y 0 ≤ y₀)
    (hsmall : δ * C * highBound y₀ A G ≤ 1 / 2)
    (henergy : ∀ t ∈ Ico (0 : ℝ) 1,
      d t ≤ A * y t + δ * C * (y t) ^ 2 + G) :
    ∀ t ∈ Icc (0 : ℝ) 1, y t ≤ highBarrier y₀ A G t := by
  apply image_le_of_liminf_slope_right_lt_deriv_boundary hy hd
  · simpa only [highBarrier, mul_zero, Real.exp_zero, mul_one] using
      hstart.trans (show y₀ ≤ y₀ + 2 * G + 1 by linarith)
  · exact highBarrier_hasDerivAt y₀ A G
  · intro t ht hcontact
    have hb := highBarrier_pos hy₀ hG A t
    have hmax := highBarrier_le_bound hy₀ hA hG ht.2.le
    have hcoef : δ * C * highBarrier y₀ A G t ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hmax (mul_nonneg hδ hC)).trans hsmall
    have hquad := mul_le_mul_of_nonneg_right hcoef hb.le
    have hforcing := twice_forcing_lt_highBarrier hy₀ hA hG ht.1
    have he := henergy t ht
    rw [hcontact] at he
    nlinarith

theorem riccati_uniform_bound {y d : ℝ → ℝ} {y₀ A C G δ : ℝ}
    (hy : ContinuousOn y (Icc (0 : ℝ) 1)) (hd : RightSlopeBound y d)
    (hy₀ : 0 ≤ y₀) (hA : 0 ≤ A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hstart : y 0 ≤ y₀) (hsmall : δ ≤ parameterThreshold y₀ A C G)
    (henergy : ∀ t ∈ Ico (0 : ℝ) 1,
      d t ≤ A * y t + δ * C * (y t) ^ 2 + G) :
    ∀ t ∈ Icc (0 : ℝ) 1, y t ≤ highBound y₀ A G := by
  intro t ht
  exact (riccati_le_highBarrier hy hd hy₀ hA hC hG hδ hstart
    (parameterThreshold_small hy₀ hC hG hδ hsmall) henergy t ht).trans
      (highBarrier_le_bound hy₀ hA hG ht.2)

/-- A convenient Grönwall upper bound with a constant independent of time
on [0,1]. The harmless coefficient A+1 avoids division by zero at A=0. -/
theorem gronwall_zero_le_exp {A ε t : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    gronwallBound 0 (A + 1) ε t ≤ ε * Real.exp (A + 1) := by
  have hAp : 0 < A + 1 := by linarith
  simp only [gronwallBound_of_K_ne_0 (ne_of_gt hAp), zero_mul, zero_add]
  have hdiv : ε / (A + 1) ≤ ε := (div_le_iff₀ hAp).mpr (by nlinarith)
  have he₀ : 0 ≤ Real.exp ((A + 1) * t) - 1 := by
    have h := Real.one_le_exp_iff.mpr (mul_nonneg hAp.le ht.1)
    linarith
  have he₁ : Real.exp ((A + 1) * t) - 1 ≤ Real.exp (A + 1) := by
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hAp.le)
    simp only [mul_one] at h
    linarith
  exact (mul_le_mul_of_nonneg_right hdiv he₀).trans
    (mul_le_mul_of_nonneg_left he₁ hε)

/-- A scalar energy envelope starting at zero is uniformly bounded by the
size of its constant forcing term. Raw norm differentiability is not used. -/
theorem linear_energy_bound {E d : ℝ → ℝ} {A ε : ℝ}
    (hE : ContinuousOn E (Icc (0 : ℝ) 1)) (hd : RightSlopeBound E d)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hstart : E 0 ≤ 0)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ E t)
    (henergy : ∀ t ∈ Ico (0 : ℝ) 1, d t ≤ A * E t + ε) :
    ∀ t ∈ Icc (0 : ℝ) 1, E t ≤ ε * Real.exp (A + 1) := by
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, d t ≤ (A + 1) * E t + ε := by
    intro t ht
    have hp := hnonneg t ⟨ht.1, ht.2.le⟩
    have he := henergy t ht
    nlinarith
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le hE hd hstart hb t ht
  simp only [sub_zero] at h
  exact h.trans (gronwall_zero_le_exp hA hε ht)

def errorConstant (A K : ℝ) : ℝ := Real.sqrt (K * Real.exp (A + 1))

theorem errorConstant_nonneg (A K : ℝ) : 0 ≤ errorConstant A K := Real.sqrt_nonneg _

theorem errorConstant_sq {K : ℝ} (hK : 0 ≤ K) (A : ℝ) :
    errorConstant A K ^ 2 = K * Real.exp (A + 1) :=
  Real.sq_sqrt (mul_nonneg hK (Real.exp_pos _).le)

section NormedEnvelopes

variable {X : Type*} [NormedAddCommGroup X]

/-- A high-energy envelope controls the genuine norm of an arbitrary
normed-space-valued family, without differentiating that norm. -/
theorem norm_le_of_high_energy {u : ℝ → X} {y d : ℝ → ℝ} {y₀ A C G δ : ℝ}
    (hy : ContinuousOn y (Icc (0 : ℝ) 1)) (hd : RightSlopeBound y d)
    (hy₀ : 0 ≤ y₀) (hA : 0 ≤ A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hstart : y 0 ≤ y₀) (hsmall : δ ≤ parameterThreshold y₀ A C G)
    (henergy : ∀ t ∈ Ico (0 : ℝ) 1,
      d t ≤ A * y t + δ * C * (y t) ^ 2 + G)
    (hcontrols : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ^ 2 ≤ y t) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ Real.sqrt (highBound y₀ A G) := by
  intro t ht
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (highBound_pos hy₀ hG A).le]
  exact (hcontrols t ht).trans
    (riccati_uniform_bound hy hd hy₀ hA hC hG hδ hstart hsmall henergy t ht)

/-- An energy forcing of size sigma squared gives a norm error of size
sigma, without differentiating a raw norm at zero. -/
theorem norm_error_le_of_energy {u v : ℝ → X} {E d : ℝ → ℝ} {A K σ : ℝ}
    (hE : ContinuousOn E (Icc (0 : ℝ) 1)) (hd : RightSlopeBound E d)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hstart : E 0 ≤ 0)
    (hcontrols : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - v t‖ ^ 2 ≤ E t)
    (henergy : ∀ t ∈ Ico (0 : ℝ) 1, d t ≤ A * E t + σ ^ 2 * K) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - v t‖ ≤ σ * errorConstant A K := by
  have hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ E t :=
    fun t ht => (sq_nonneg _).trans (hcontrols t ht)
  have hb := linear_energy_bound hE hd hA (mul_nonneg (sq_nonneg σ) hK)
    hstart hnonneg henergy
  intro t ht
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ (errorConstant_nonneg A K))).mp
  calc
    ‖u t - v t‖ ^ 2 ≤ E t := hcontrols t ht
    _ ≤ (σ ^ 2 * K) * Real.exp (A + 1) := hb t ht
    _ = (σ * errorConstant A K) ^ 2 := by rw [mul_pow, errorConstant_sq hK]; ring

/-- The square-root pulse rate follows from the same energy estimate by
the exact identity (sqrt delta)^2=delta for nonnegative delta. -/
theorem norm_error_le_sqrt_of_energy {u v : ℝ → X} {E d : ℝ → ℝ} {A K δ : ℝ}
    (hE : ContinuousOn E (Icc (0 : ℝ) 1)) (hd : RightSlopeBound E d)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hstart : E 0 ≤ 0)
    (hcontrols : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - v t‖ ^ 2 ≤ E t)
    (henergy : ∀ t ∈ Ico (0 : ℝ) 1, d t ≤ A * E t + δ * K) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - v t‖ ≤ Real.sqrt δ * errorConstant A K := by
  exact norm_error_le_of_energy hE hd hA hK (Real.sqrt_nonneg δ) hstart hcontrols
    (by simpa only [Real.sq_sqrt hδ] using henergy)

/-- Uniform norm bounds with a scalar rate tending to zero give actual
uniform convergence on the complete fixed time interval. -/
theorem tendstoUniformlyOn_of_norm_error_bound {ι : Type*} {l : Filter ι}
    {u : ι → ℝ → X} {v : ℝ → X} {σ : ι → ℝ} {K : ℝ}
    (hσ : Tendsto σ l (𝓝 0))
    (hbound : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖u i t - v t‖ ≤ σ i * K) :
    TendstoUniformlyOn u v l (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hlim : Tendsto (fun i => σ i * K) l (𝓝 0) := by
    simpa only [zero_mul] using hσ.mul_const K
  have hsmall : ∀ᶠ i in l, σ i * K < ε := hlim.eventually (Iio_mem_nhds hε)
  filter_upwards [hbound, hsmall] with i hi hs
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact (hi t ht).trans_lt hs

/-- A family of explicit low-energy inequalities yields uniform convergence
in the actual normed state space. All regularity and energy inputs remain
eventual hypotheses on the parameter family. -/
theorem tendstoUniformlyOn_of_energy {ι : Type*} {l : Filter ι}
    {u : ι → ℝ → X} {v : ℝ → X} {E d : ι → ℝ → ℝ} {σ : ι → ℝ} {A K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hσlim : Tendsto σ l (𝓝 0))
    (hσ : ∀ᶠ i in l, 0 ≤ σ i)
    (hE : ∀ᶠ i in l, ContinuousOn (E i) (Icc (0 : ℝ) 1))
    (hd : ∀ᶠ i in l, RightSlopeBound (E i) (d i))
    (hstart : ∀ᶠ i in l, E i 0 ≤ 0)
    (hcontrols : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖u i t - v t‖ ^ 2 ≤ E i t)
    (henergy : ∀ᶠ i in l, ∀ t ∈ Ico (0 : ℝ) 1,
      d i t ≤ A * E i t + σ i ^ 2 * K) :
    TendstoUniformlyOn u v l (Icc (0 : ℝ) 1) := by
  apply tendstoUniformlyOn_of_norm_error_bound hσlim
  filter_upwards [hσ, hE, hd, hstart, hcontrols, henergy] with i hiσ hiE hid hi0 hic hie
  exact norm_error_le_of_energy hiE hid hA hK hiσ hi0 hic hie

/-- In particular a delta-squared energy forcing gives a linear delta
norm rate and a genuine one-sided small-parameter uniform limit. -/
theorem tendstoUniformlyOn_linear_of_energy
    {u : ℝ → ℝ → X} {v : ℝ → X} {E d : ℝ → ℝ → ℝ} {A K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hE : ∀ᶠ δ : ℝ in 𝓝[>] 0, ContinuousOn (E δ) (Icc (0 : ℝ) 1))
    (hd : ∀ᶠ δ : ℝ in 𝓝[>] 0, RightSlopeBound (E δ) (d δ))
    (hstart : ∀ᶠ δ : ℝ in 𝓝[>] 0, E δ 0 ≤ 0)
    (hcontrols : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u δ t - v t‖ ^ 2 ≤ E δ t)
    (henergy : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ t ∈ Ico (0 : ℝ) 1, d δ t ≤ A * E δ t + δ ^ 2 * K) :
    TendstoUniformlyOn u v (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  apply tendstoUniformlyOn_of_energy hA hK
    (tendsto_id.mono_left nhdsWithin_le_nhds) _ hE hd hstart hcontrols henergy
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact le_of_lt hδ

/-- A delta energy forcing gives the square-root delta norm rate and the
same genuine uniform limit; this is the scale of the shifted free pulse. -/
theorem tendstoUniformlyOn_sqrt_of_energy
    {u : ℝ → ℝ → X} {v : ℝ → X} {E d : ℝ → ℝ → ℝ} {A K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hE : ∀ᶠ δ : ℝ in 𝓝[>] 0, ContinuousOn (E δ) (Icc (0 : ℝ) 1))
    (hd : ∀ᶠ δ : ℝ in 𝓝[>] 0, RightSlopeBound (E δ) (d δ))
    (hstart : ∀ᶠ δ : ℝ in 𝓝[>] 0, E δ 0 ≤ 0)
    (hcontrols : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u δ t - v t‖ ^ 2 ≤ E δ t)
    (henergy : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ t ∈ Ico (0 : ℝ) 1, d δ t ≤ A * E δ t + δ * K) :
    TendstoUniformlyOn u v (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt₀ : ContinuousAt Real.sqrt (0 : ℝ) := Real.continuous_sqrt.continuousAt
    simpa only [Real.sqrt_zero] using
      hsqrt₀.tendsto.mono_left nhdsWithin_le_nhds
  apply tendstoUniformlyOn_of_norm_error_bound hsqrt
  filter_upwards [hE, hd, hstart, hcontrols, henergy, self_mem_nhdsWithin]
    with δ hiE hid hi0 hic hie hδ
  exact norm_error_le_sqrt_of_energy hiE hid hA hK (le_of_lt hδ) hi0 hic hie

end NormedEnvelopes

/-- A small-parameter family eventually satisfies the explicit Riccati
threshold. The threshold depends only on the fixed energy constants. -/
theorem eventually_parameter_small {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    {y₀ A C G : ℝ} (hy₀ : 0 ≤ y₀) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hδ : Tendsto δ l (𝓝 0)) :
    ∀ᶠ i in l, δ i ≤ parameterThreshold y₀ A C G :=
  (hδ.eventually (Iio_mem_nhds (parameterThreshold_pos hy₀ hC hG A))).mono
    (fun _ hi => hi.le)

/-- The high-energy comparison gives a bound uniform in both time and all
sufficiently small parameters. It assumes the energy inequalities, not the
desired high norm bound. -/
theorem eventually_norm_le_of_high_energy
    {X : Type*} [NormedAddCommGroup X] {ι : Type*} {l : Filter ι}
    {u : ι → ℝ → X} {y d : ι → ℝ → ℝ} {δ : ι → ℝ} {y₀ A C G : ℝ}
    (hy₀ : 0 ≤ y₀) (hA : 0 ≤ A) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hδlim : Tendsto δ l (𝓝 0)) (hδ : ∀ᶠ i in l, 0 ≤ δ i)
    (hy : ∀ᶠ i in l, ContinuousOn (y i) (Icc (0 : ℝ) 1))
    (hd : ∀ᶠ i in l, RightSlopeBound (y i) (d i))
    (hstart : ∀ᶠ i in l, y i 0 ≤ y₀)
    (henergy : ∀ᶠ i in l, ∀ t ∈ Ico (0 : ℝ) 1,
      d i t ≤ A * y i t + δ i * C * (y i t) ^ 2 + G)
    (hcontrols : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖u i t‖ ^ 2 ≤ y i t) :
    ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u i t‖ ≤ Real.sqrt (highBound y₀ A G) := by
  filter_upwards [hδ, hy, hd, hstart, henergy, hcontrols,
    eventually_parameter_small hy₀ hC hG hδlim] with i hiδ hiy hid hi0 hie hic his
  exact norm_le_of_high_energy hiy hid hy₀ hA hC hG hiδ hi0 his hie hic

section Residuals

variable {X Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def residualConstant (ν C_A C_B M : ℝ) : ℝ := ν * C_A * M + C_B * M ^ 2

theorem residualConstant_nonneg {ν C_A C_B M : ℝ}
    (hν : 0 ≤ ν) (hA : 0 ≤ C_A) (hB : 0 ≤ C_B) (hM : 0 ≤ M) :
    0 ≤ residualConstant ν C_A C_B M := by
  unfold residualConstant
  positivity

/-- A high-space bound controls the small residual in a possibly different
lower-order normed space. The supplied operator estimates remain explicit;
there is no claim that a derivative is bounded on one unchanged H^m space. -/
theorem scaled_residual_norm_le (A B : X → Z) (x : X) {ν C_A C_B M δ : ℝ}
    (hν : 0 ≤ ν) (hA : 0 ≤ C_A) (hB : 0 ≤ C_B) (hδ : 0 ≤ δ)
    (hx : ‖x‖ ≤ M) (hAx : ‖A x‖ ≤ C_A * ‖x‖)
    (hBx : ‖B x‖ ≤ C_B * ‖x‖ ^ 2) :
    ‖δ • (ν • A x + B x)‖ ≤ δ * residualConstant ν C_A C_B M := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  apply mul_le_mul_of_nonneg_left _ hδ
  calc
    ‖ν • A x + B x‖ ≤ ‖ν • A x‖ + ‖B x‖ := norm_add_le _ _
    _ = ν * ‖A x‖ + ‖B x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hν]
    _ ≤ ν * (C_A * ‖x‖) + C_B * ‖x‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hAx hν) hBx
    _ ≤ ν * (C_A * M) + C_B * M ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hA) hν)
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg x) hM).mpr hx) hB)
    _ = residualConstant ν C_A C_B M := by unfold residualConstant; ring

/-- The shifted free pulse also contains a linear mixed term and a fixed
viscous shift. Every term is bounded on the lower-order space before the
square-root rate is extracted. -/
theorem shifted_residual_norm_le (A B Q : X → Z) (x : X) (z : Z)
    {ν C_A C_B C_Q C_z M δ σ : ℝ}
    (hν : 0 ≤ ν) (hA : 0 ≤ C_A) (hB : 0 ≤ C_B) (hQ : 0 ≤ C_Q)
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hδσ : δ ≤ σ)
    (hx : ‖x‖ ≤ M) (hAx : ‖A x‖ ≤ C_A * ‖x‖)
    (hBx : ‖B x‖ ≤ C_B * ‖x‖ ^ 2)
    (hQx : ‖Q x‖ ≤ C_Q * ‖x‖) (hz : ‖z‖ ≤ C_z) :
    ‖σ • Q x + δ • (ν • A x + B x) + σ • z‖ ≤
      σ * (C_Q * M + residualConstant ν C_A C_B M + C_z) := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  have hres := scaled_residual_norm_le A B x hν hA hB hδ hx hAx hBx
  have hres' : ‖δ • (ν • A x + B x)‖ ≤ σ * residualConstant ν C_A C_B M :=
    hres.trans (mul_le_mul_of_nonneg_right hδσ (residualConstant_nonneg hν hA hB hM))
  have hQ' : ‖σ • Q x‖ ≤ σ * (C_Q * M) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left
      (hQx.trans (mul_le_mul_of_nonneg_left hx hQ)) hσ
  have hz' : ‖σ • z‖ ≤ σ * C_z := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left hz hσ
  calc
    _ ≤ ‖σ • Q x‖ + ‖δ • (ν • A x + B x)‖ + ‖σ • z‖ := norm_add₃_le
    _ ≤ σ * (C_Q * M) + σ * residualConstant ν C_A C_B M + σ * C_z :=
      add_le_add (add_le_add hQ' hres') hz'
    _ = _ := by ring

end Residuals

theorem le_sqrt_of_unit_interval {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    δ ≤ Real.sqrt δ := by
  apply (sq_le_sq₀ hδ.1 (Real.sqrt_nonneg δ)).mp
  rw [Real.sq_sqrt hδ.1]
  nlinarith [mul_nonneg hδ.1 (sub_nonneg.mpr hδ.2)]

/-- Concrete square-root scaling of the shifted-pulse residual, with all
high-to-low operator norm estimates and the fixed shift norm explicit. -/
theorem shifted_residual_norm_le_sqrt
    {X Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A B Q : X → Z) (x : X) (z : Z) {ν C_A C_B C_Q C_z M δ : ℝ}
    (hν : 0 ≤ ν) (hA : 0 ≤ C_A) (hB : 0 ≤ C_B) (hQ : 0 ≤ C_Q)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hx : ‖x‖ ≤ M)
    (hAx : ‖A x‖ ≤ C_A * ‖x‖) (hBx : ‖B x‖ ≤ C_B * ‖x‖ ^ 2)
    (hQx : ‖Q x‖ ≤ C_Q * ‖x‖) (hz : ‖z‖ ≤ C_z) :
    ‖Real.sqrt δ • Q x + δ • (ν • A x + B x) + Real.sqrt δ • z‖ ≤
      Real.sqrt δ * (C_Q * M + residualConstant ν C_A C_B M + C_z) :=
  shifted_residual_norm_le A B Q x z hν hA hB hQ hδ.1 (Real.sqrt_nonneg δ)
    (le_sqrt_of_unit_interval hδ) hx hAx hBx hQx hz

/-- A customary cubic high-energy pairing estimate yields the Riccati
inequality for a squared-energy envelope. This algebraic conversion uses
only the visible norm domination and the unit upper bound on delta;
the actual PDE pairing estimate is still an assumption. -/
theorem cubic_pairing_to_riccati
    {X : Type*} [NormedAddCommGroup X] (x : X) {y d A C F δ : ℝ}
    (hC : 0 ≤ C) (hδ : δ ∈ Icc (0 : ℝ) 1) (hcontrols : ‖x‖ ^ 2 ≤ y)
    (hpairing : d ≤ 2 * A * y + 2 * δ * C * ‖x‖ ^ 3 + 2 * ‖x‖ * F) :
    d ≤ (2 * A + C + 1) * y + δ * C * y ^ 2 + F ^ 2 := by
  have hy : 0 ≤ y := (sq_nonneg _).trans hcontrols
  have hquartic : ‖x‖ ^ 4 ≤ y ^ 2 := by
    have h := (sq_le_sq₀ (sq_nonneg ‖x‖) hy).mpr hcontrols
    nlinarith only [h]
  have hcubic : 2 * ‖x‖ ^ 3 ≤ y + y ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖x‖ ^ 2)]
  have hforcing : 2 * ‖x‖ * F ≤ y + F ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - F)]
  have hscaled := mul_le_mul_of_nonneg_left hcubic (mul_nonneg hδ.1 hC)
  have hlinear : δ * C * y ≤ C * y := by
    have h := mul_le_mul_of_nonneg_right hδ.2 (mul_nonneg hC hy)
    nlinarith only [h]
  nlinarith

/-- Young's inequality converts the customary energy pairing estimate
with a norm-bounded residual into the squared forcing used above. -/
theorem energy_pairing_to_squared_bound
    {X : Type*} [NormedAddCommGroup X] (e r : X) {E d A σ K : ℝ}
    (hσ : 0 ≤ σ) (hK : 0 ≤ K) (hE : ‖e‖ ^ 2 ≤ E) (hr : ‖r‖ ≤ σ * K)
    (hpairing : d ≤ 2 * A * E + 2 * ‖e‖ * ‖r‖) :
    d ≤ (2 * A + 1) * E + σ ^ 2 * K ^ 2 := by
  have hr₂ := (sq_le_sq₀ (norm_nonneg r) (mul_nonneg hσ hK)).mpr hr
  nlinarith [sq_nonneg (‖e‖ - ‖r‖)]

/-- The norm estimate also follows directly from a customary energy
pairing inequality and an actual lower-order residual norm bound. -/
theorem norm_error_le_of_pairing_energy
    {X : Type*} [NormedAddCommGroup X] {u v r : ℝ → X}
    {E d : ℝ → ℝ} {A K σ : ℝ}
    (hE : ContinuousOn E (Icc (0 : ℝ) 1)) (hd : RightSlopeBound E d)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hstart : E 0 ≤ 0)
    (hcontrols : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - v t‖ ^ 2 ≤ E t)
    (hresidual : ∀ t ∈ Ico (0 : ℝ) 1, ‖r t‖ ≤ σ * K)
    (hpairing : ∀ t ∈ Ico (0 : ℝ) 1,
      d t ≤ 2 * A * E t + 2 * ‖u t - v t‖ * ‖r t‖) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u t - v t‖ ≤ σ * errorConstant (2 * A + 1) (K ^ 2) := by
  apply norm_error_le_of_energy hE hd (by linarith) (sq_nonneg K) hσ hstart hcontrols
  intro t ht
  exact energy_pairing_to_squared_bound (u t - v t) (r t) hσ hK
    (hcontrols t ⟨ht.1, ht.2.le⟩) (hresidual t ht) (hpairing t ht)

end FlowAnalysis.ScaledEstimates
