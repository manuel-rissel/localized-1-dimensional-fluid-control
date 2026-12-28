module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports
public import FlowAnalysis.ZeroMeanTests

@[expose] public section

/-!
# The actual logarithmic Hessian at a two-dimensional Green pole

The potential here is one half of the logarithm of the sum of the squares
of the two coordinates: the logarithm of the Euclidean radius. The ambient
product Banach space has its standard maximum norm; the explicit coordinate
formula avoids identifying that norm with the Euclidean radius.

The derivative and Hessian are actual Fréchet derivatives. The periodic
Green distribution, its local smooth remainder, and the torus kernel
representation are not constructed by this module.
-/

namespace FlowAnalysis.GreenLogarithm

open Set Filter
open scoped Topology

abbrev Plane := ℝ × ℝ

def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

def squareRadius (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

def quarterTurn (p : Plane) : Plane := (-p.2, p.1)

noncomputable def logRadius (p : Plane) : ℝ := (1 / 2 : ℝ) * Real.log (squareRadius p)

theorem squareRadius_pos {p : Plane} (hp : p ≠ 0) : 0 < squareRadius p := by
  have hn : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Prod.ext h.1 h.2)
  rcases hn with h | h <;> dsimp [squareRadius] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_pos_of_ne_zero h]

theorem squareRadius_eq_dot (p : Plane) : squareRadius p = dot p p := by
  simp [squareRadius, dot, pow_two]

theorem logRadius_eq_log_sqrt (p : Plane) :
    logRadius p = Real.log (Real.sqrt (squareRadius p)) := by
  rw [Real.log_sqrt (by dsimp [squareRadius]; positivity)]
  simp [logRadius, div_eq_mul_inv, mul_comm]

theorem squareRadius_hasFDerivAt (p : Plane) :
    HasFDerivAt squareRadius
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  unfold squareRadius
  simpa [nsmul_eq_mul, Pi.add_def] using
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)

theorem dot_hasFDerivAt (p e : Plane) :
    HasFDerivAt (fun q => dot q e)
      (e.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        e.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul_const e.1).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul_const e.2)

/-- The first derivative is computed from the logarithm chain rule. -/
theorem fderiv_logRadius {p : Plane} (hp : p ≠ 0) (v : Plane) :
    fderiv ℝ logRadius p v = dot p v / squareRadius p := by
  have hq := (squareRadius_pos hp).ne'
  have hd := ((squareRadius_hasFDerivAt p).log hq).const_mul (1 / 2 : ℝ)
  change fderiv ℝ (fun q => (1 / 2 : ℝ) * Real.log (squareRadius q)) p v = _
  rw [hd.fderiv]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, dot]
  field_simp

/-- Differentiating the actual first derivative gives the logarithmic
Hessian, including its negative rank-one term and exact factor two. -/
theorem fderiv_fderiv_logRadius {p : Plane} (hp : p ≠ 0) (e v : Plane) :
    fderiv ℝ (fun q => fderiv ℝ logRadius q e) p v =
      dot v e / squareRadius p -
        2 * dot p e * dot p v / squareRadius p ^ 2 := by
  have hq := (squareRadius_pos hp).ne'
  have heq : (fun q => fderiv ℝ logRadius q e) =ᶠ[𝓝 p]
      (fun q => dot q e * (squareRadius q)⁻¹) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq'
    simpa only [div_eq_mul_inv] using fderiv_logRadius hq' e
  rw [heq.fderiv_eq]
  have hinv := (hasDerivAt_inv hq).comp_hasFDerivAt p (squareRadius_hasFDerivAt p)
  have hd := (dot_hasFDerivAt p e).mul hinv
  change HasFDerivAt (fun q => dot q e * (squareRadius q)⁻¹) _ p at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    dot, Function.comp_def]
  field_simp
  ring

/-- The Hessian applied to a vector, written in the actual coordinate
directions. This definition contains derivatives, not the target formula. -/
noncomputable def hessianColumn (p e : Plane) : Plane :=
  (fderiv ℝ (fun q => fderiv ℝ logRadius q e) p (1, 0),
    fderiv ℝ (fun q => fderiv ℝ logRadius q e) p (0, 1))

theorem hessianColumn_formula {p : Plane} (hp : p ≠ 0) (e : Plane) :
    hessianColumn p e = (squareRadius p)⁻¹ • e -
      (2 * dot p e / squareRadius p ^ 2) • p := by
  ext <;> simp [hessianColumn, fderiv_fderiv_logRadius hp, dot,
    div_eq_mul_inv] <;> ring

theorem dot_quarterTurn (e : Plane) : dot (quarterTurn e) e = 0 := by
  simp [dot, quarterTurn]
  ring

theorem squareRadius_quarterTurn (e : Plane) :
    squareRadius (quarterTurn e) = squareRadius e := by
  simp [squareRadius, quarterTurn, add_comm]

theorem squareRadius_smul (t : ℝ) (p : Plane) :
    squareRadius (t • p) = t ^ 2 * squareRadius p := by
  simp [squareRadius, mul_pow, mul_add]

theorem quarterTurn_ne_zero {e : Plane} (he : e ≠ 0) : quarterTurn e ≠ 0 := by
  intro h
  apply he
  have hx := congrArg Prod.snd h
  have hy := congrArg Prod.fst h
  simp only [quarterTurn, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at hx hy
  exact Prod.ext hx hy

/-- Along a ray perpendicular to a nonzero vector, the rank-one Hessian
term vanishes exactly. The remaining singularity is inverse-square. -/
theorem hessianColumn_perpendicular_ray {e : Plane} (he : e ≠ 0)
    {t : ℝ} (ht : t ≠ 0) :
    hessianColumn (t • quarterTurn e) e =
      (t ^ 2 * squareRadius e)⁻¹ • e := by
  have hp : t • quarterTurn e ≠ 0 := smul_ne_zero ht (quarterTurn_ne_zero he)
  rw [hessianColumn_formula hp, squareRadius_smul, squareRadius_quarterTurn]
  have hd : dot (t • quarterTurn e) e = 0 := by
    simp [dot, quarterTurn]
    ring
  simp [hd]

/-- A scalar witness of the pole, convenient for comparing with bounded
smooth remainders: its value is exactly the inverse square of ray time. -/
theorem dot_hessianColumn_perpendicular_ray {e : Plane} (he : e ≠ 0)
    {t : ℝ} (ht : t ≠ 0) :
    dot e (hessianColumn (t • quarterTurn e) e) = (t ^ 2)⁻¹ := by
  rw [hessianColumn_perpendicular_ray he ht]
  have hq := (squareRadius_pos he).ne'
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  change e.1 * ((t ^ 2 * squareRadius e)⁻¹ * e.1) +
    e.2 * ((t ^ 2 * squareRadius e)⁻¹ * e.2) = _
  field_simp
  dsimp [squareRadius]

noncomputable def poleSequence (e : Plane) (n : ℕ) : Plane :=
  (1 / ((n : ℝ) + 1)) • quarterTurn e

theorem poleSequence_ne_zero {e : Plane} (he : e ≠ 0) (n : ℕ) :
    poleSequence e n ≠ 0 := by
  apply smul_ne_zero _ (quarterTurn_ne_zero he)
  exact one_div_ne_zero (by positivity)

theorem poleSequence_tendsto (e : Plane) :
    Tendsto (poleSequence e) atTop (𝓝 (0 : Plane)) := by
  unfold poleSequence
  simpa only [zero_smul] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ))).smul_const (quarterTurn e)

theorem poleSequence_tendsto_punctured {e : Plane} (he : e ≠ 0) :
    Tendsto (poleSequence e) atTop (𝓝[≠] (0 : Plane)) := by
  exact tendsto_nhdsWithin_iff.mpr
    ⟨poleSequence_tendsto e, Filter.Eventually.of_forall (poleSequence_ne_zero he)⟩

theorem dot_hessianColumn_poleSequence {e : Plane} (he : e ≠ 0) (n : ℕ) :
    dot e (hessianColumn (poleSequence e n) e) = ((n : ℝ) + 1) ^ 2 := by
  rw [poleSequence, dot_hessianColumn_perpendicular_ray he (one_div_ne_zero (by positivity))]
  simp

/-- An actual divergent sequence of Hessian values, at points tending to the
pole. This proves unboundedness, rather than merely displaying a singular
algebraic expression. -/
theorem dot_hessianColumn_tendsto_atTop {e : Plane} (he : e ≠ 0) :
    Tendsto (fun n => dot e (hessianColumn (poleSequence e n) e)) atTop atTop := by
  simp_rw [dot_hessianColumn_poleSequence he]
  exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

theorem dot_continuousAt {R : Plane → Plane} (hR : ContinuousAt R (0 : Plane)) (e : Plane) :
    ContinuousAt (fun p => dot e (R p)) (0 : Plane) :=
  (continuousAt_const.mul hR.fst).add (continuousAt_const.mul hR.snd)

/-- A nonzero multiple of the logarithmic Hessian cannot become constant
near the pole after addition of a remainder continuous at the pole.
The remainder is an actual function, and its limiting value is used in the
contradiction. No assertion about a periodic Green remainder is assumed. -/
theorem not_constant_with_continuous_remainder {e : Plane} (he : e ≠ 0)
    {a : ℝ} (ha : a ≠ 0) {R : Plane → Plane} (hR : ContinuousAt R (0 : Plane)) :
    ¬ ∃ C : Plane, ∀ᶠ p in 𝓝[≠] (0 : Plane), a • hessianColumn p e + R p = C := by
  rintro ⟨C, hC⟩
  have heq : (fun n => dot e (hessianColumn (poleSequence e n) e)) =ᶠ[atTop]
      (fun n => (dot e C - dot e (R (poleSequence e n))) / a) := by
    filter_upwards [(poleSequence_tendsto_punctured he).eventually hC] with n hn
    have hd := congrArg (dot e) hn
    have hd' : a * dot e (hessianColumn (poleSequence e n) e) +
        dot e (R (poleSequence e n)) = dot e C := by
      change e.1 * (a * (hessianColumn (poleSequence e n) e).1 + (R (poleSequence e n)).1) +
        e.2 * (a * (hessianColumn (poleSequence e n) e).2 + (R (poleSequence e n)).2) =
          e.1 * C.1 + e.2 * C.2 at hd
      dsimp [dot]
      nlinarith [hd]
    apply (eq_div_iff ha).mpr
    nlinarith [hd']
  have hlim : Tendsto (fun n : ℕ => (dot e C - dot e (R (poleSequence e n))) / a)
      atTop (𝓝 ((dot e C - dot e (R 0)) / a)) :=
    (tendsto_const_nhds.sub
      ((dot_continuousAt hR e).tendsto.comp (poleSequence_tendsto e))).div_const a
  exact not_tendsto_nhds_of_tendsto_atTop (dot_hessianColumn_tendsto_atTop he)
    ((dot e C - dot e (R 0)) / a) (hlim.congr' heq.symm)

/-- The analytic-kernel contradiction in its precise local-coordinate form.
If an analytic vector kernel on a connected region has the proved logarithmic
pole plus a continuous remainder, an actual localized zero-mean smooth test
detects one of its components. Analyticity, the connected region and the
Green-type decomposition are explicit inputs; none is asserted for the
periodic Green distribution by this theorem. -/
theorem exists_zero_mean_test_detecting_kernel {O D : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty) (hOD : O ⊆ D) (hD : IsPreconnected D)
    (hnear : ∀ᶠ p in 𝓝[≠] (0 : Plane), p ∈ D)
    {K : Plane → Plane}
    (hK₁ : AnalyticOnNhd ℝ (fun p => (K p).1) D)
    (hK₂ : AnalyticOnNhd ℝ (fun p => (K p).2) D)
    {e : Plane} (he : e ≠ 0) {a : ℝ} (ha : a ≠ 0)
    {R : Plane → Plane} (hR : ContinuousAt R (0 : Plane))
    (hmodel : ∀ᶠ p in 𝓝[≠] (0 : Plane), K p = a • hessianColumn p e + R p) :
    ∃ φ : Plane → ℝ, ZeroMeanTests.IsTest O φ ∧ (∫ p, φ p) = 0 ∧
      ((∫ p, φ p * (K p).1) ≠ 0 ∨ (∫ p, φ p * (K p).2) ≠ 0) := by
  by_contra! hann
  obtain ⟨c₁, hc₁⟩ := ZeroMeanTests.analytic_constant_of_zero_mean_annihilator
    hO hne hOD hD hK₁ (fun φ hφ hz => (hann φ hφ hz).1)
  obtain ⟨c₂, hc₂⟩ := ZeroMeanTests.analytic_constant_of_zero_mean_annihilator
    hO hne hOD hD hK₂ (fun φ hφ hz => (hann φ hφ hz).2)
  apply not_constant_with_continuous_remainder he ha hR
  refine ⟨(c₁, c₂), ?_⟩
  filter_upwards [hnear, hmodel] with p hp hmod
  rw [← hmod]
  exact Prod.ext (hc₁ p hp) (hc₂ p hp)

end FlowAnalysis.GreenLogarithm
