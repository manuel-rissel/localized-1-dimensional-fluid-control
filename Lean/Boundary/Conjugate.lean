module
public import Boundary.Parametrization

/-!
# A potential and its conjugate in the upper half-plane

Away from the wall the logarithm and the arctangent are smooth.
Their directional derivatives differ by a quarter-turn of the direction.
Both operator norms admit the same integrable majorant locally in height.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set MeasureTheory Spatial Filter Real
open scoped Topology

def logPotential (s : ℝ → ℝ) (z : Plane) := (∫ y, kernel s z.1 z.2 y) / Real.pi
def angleStream (s : ℝ → ℝ) (z : Plane) := -(∫ y, angle s z.1 z.2 y) / Real.pi

variable {s : ℝ → ℝ} {z : Plane}

private def logD (s : ℝ → ℝ) (z : Plane) (y : ℝ) : Plane →L[ℝ] ℝ :=
  Transit.dot (slope s z.1 z.2 1 0 y, slope s z.1 z.2 0 1 y)

private def angleD (s : ℝ → ℝ) (z : Plane) (y : ℝ) : Plane →L[ℝ] ℝ :=
  Transit.dot (-slope s z.1 z.2 0 1 y, slope s z.1 z.2 1 0 y)

private lemma logD_apply (s : ℝ → ℝ) (z : Plane) (y : ℝ) (w : Plane) :
    logD s z y w = slope s z.1 z.2 w.1 w.2 y := by
  simp [logD,Transit.dot,slope]
  ring

private lemma angleD_apply (s : ℝ → ℝ) (z : Plane) (y : ℝ) (w : Plane) :
    angleD s z y w = slope s z.1 z.2 w.2 (-w.1) y := by
  simp [angleD,Transit.dot,slope]
  ring

private lemma logD_spec (s : ℝ → ℝ) (z : Plane) (hz : 0 < z.2) (y : ℝ) :
    HasFDerivAt (fun p : Plane => kernel s p.1 p.2 y) (logD s z y) z := by
  have hx : DifferentiableAt ℝ (fun p : Plane => kernel s p.1 p.2 y) z := by
    unfold kernel
    fun_prop (disch := positivity)
  apply hx.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  have hl : HasDerivAt (fun t : ℝ => (z.1+t*w.1,z.2+t*w.2)) w 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const w.1).const_add z.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).mul_const w.2).const_add z.2)
  have hl' := hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [logD_apply]
  apply hl'.unique
  simpa only [zero_mul,add_zero,Function.comp_def] using
    slope_deriv s z.1 z.2 w.1 w.2 y 0 (by simpa using hz)

private lemma angleD_spec (s : ℝ → ℝ) (z : Plane) (hz : 0 < z.2) (y : ℝ) :
    HasFDerivAt (fun p : Plane => angle s p.1 p.2 y) (angleD s z y) z := by
  have hx : DifferentiableAt ℝ (fun p : Plane => angle s p.1 p.2 y) z := by
    unfold angle
    have h : DifferentiableAt ℝ (fun p : Plane => (p.1 - s y)/p.2) z := by
      fun_prop (disch := positivity)
    exact (h.hasFDerivAt.arctan.const_mul (flux y)).differentiableAt
  apply hx.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  have hl : HasDerivAt (fun t : ℝ => (z.1+t*w.1,z.2+t*w.2)) w 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const w.1).const_add z.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).mul_const w.2).const_add z.2)
  have hl' := hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [angleD_apply]
  apply hl'.unique
  have h₁ := (((hasDerivAt_id' (0:ℝ)).mul_const w.1).const_add z.1).sub_const (s y)
  have h₂ := ((hasDerivAt_id' (0:ℝ)).mul_const w.2).const_add z.2
  apply (((h₁.div h₂ (by simpa using hz.ne')).arctan).const_mul (flux y)).congr_deriv
  have hp : 0 < (s y - z.1)^2 + z.2^2 := by positivity
  simp only [Pi.div_apply,zero_mul,add_zero,one_mul,slope]
  field_simp
  ring

private lemma slope_control (s : ℝ → ℝ) (z : Plane) (y δ : ℝ) (hd : 0 < δ) (hz : δ ≤ z.2)
    (w : Plane) :
    ‖slope s z.1 z.2 w.1 w.2 y‖ ≤ |flux y| * (2 / δ) * ‖w‖ := by
  refine (slope_bound s z.1 z.2 _ _ y δ hd hz).trans ?_
  rw [mul_assoc,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply div_le_div_of_nonneg_right _ hd.le
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

private lemma log_bound (s : ℝ → ℝ) (z : Plane) (y δ : ℝ) (hd : 0 < δ) (hz : δ ≤ z.2) :
    ‖logD s z y‖ ≤ |flux y| * (2 / δ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [logD_apply]
  exact slope_control s z y δ hd hz w

private lemma angle_bound (s : ℝ → ℝ) (z : Plane) (y δ : ℝ) (hd : 0 < δ) (hz : δ ≤ z.2) :
    ‖angleD s z y‖ ≤ |flux y| * (2 / δ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [angleD_apply]
  simpa only [Prod.norm_def,norm_neg,max_comm] using slope_control s z y δ hd hz (w.2,-w.1)

private lemma slope_cont (hs : Continuous s) (hz : 0 < z.2) (u v : ℝ) :
    Continuous (slope s z.1 z.2 u v) := by
  have hf := flux_continuous
  unfold slope
  fun_prop (disch := intro y; positivity)

private lemma log_cont (hs : Continuous s) (hz : 0 < z.2) : Continuous (logD s z) :=
  ((slope_cont hs hz 1 0).smul continuous_const).add
    ((slope_cont hs hz 0 1).smul continuous_const)

private lemma angle_cont (hs : Continuous s) (hz : 0 < z.2) : Continuous (angleD s z) :=
  ((slope_cont hs hz 0 1).neg.smul continuous_const).add
    ((slope_cont hs hz 1 0).smul continuous_const)

private lemma kernel_integrable (hs : Continuous s) (hz : 0 < z.2) :
    Integrable (kernel s z.1 z.2) := by
  have h : Continuous (kernel s z.1 z.2) := by
    have hf := flux_continuous
    unfold kernel
    fun_prop (disch := intro y; positivity)
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1:ℝ)) (b := 4))
  intro y hy
  by_contra hn
  exact hy (by simp [kernel,off_gates (fun h => hn (band h))])

private theorem differentiate (F : Plane → ℝ → ℝ) (D : Plane → ℝ → Plane →L[ℝ] ℝ)
    (hz : 0 < z.2) (hi : ∀ p : Plane, 0 < p.2 → Integrable (F p))
    (hc : Continuous (D z))
    (hb : ∀ p y δ, 0 < δ → δ ≤ p.2 → ‖D p y‖ ≤ |flux y| * (2/δ))
    (hd : ∀ p : Plane, 0 < p.2 → ∀ y, HasFDerivAt (fun x => F x y) (D p y) p) :
    Integrable (D z) ∧ HasFDerivAt (fun x => ∫ y, F x y) (∫ y, D z y) z := by
  have ho : {p : Plane | z.2/2 < p.2} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds (half_lt_self hz)
  have hm := flux_integrable.abs.mul_const (2/(z.2/2))
  have hh := half_pos hz
  refine ⟨hm.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun y => hb z y _ hh (half_lt_self hz).le),?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D) ho ?_
    (hi z hz) hc.aestronglyMeasurable ?_ hm ?_
  · filter_upwards [ho] with p hp using (hi p (hh.trans hp)).aestronglyMeasurable
  · filter_upwards with y p hp using hb p y _ hh (show z.2/2 < p.2 from hp).le
  · filter_upwards with y p hp using hd p (hh.trans hp) y

/-- Differentiating the two explicit integrals gives the conjugacy
relations for the convention ∇H = J∇ψ. -/
theorem conjugate (hs : Continuous s) (hz : z ∈ upper) :
    DifferentiableAt ℝ (logPotential s) z ∧ DifferentiableAt ℝ (angleStream s) z ∧
    fderiv ℝ (logPotential s) z (1,0) = -fderiv ℝ (angleStream s) z (0,1) ∧
    fderiv ℝ (logPotential s) z (0,1) = fderiv ℝ (angleStream s) z (1,0) := by
  obtain ⟨hi,hD⟩ := differentiate (fun p => kernel s p.1 p.2) (logD s)
    (show 0 < z.2 from hz) (fun _ hb => kernel_integrable hs hb)
    (log_cont hs hz) (log_bound s) (logD_spec s)
  obtain ⟨hj,hA⟩ := differentiate (fun p => angle s p.1 p.2) (angleD s)
    (show 0 < z.2 from hz) (fun p _ => angle_int hs p.1 p.2)
    (angle_cont hs hz) (angle_bound s) (angleD_spec s)
  have h₁ : HasFDerivAt (logPotential s) (π⁻¹ • ∫ y, logD s z y) z := by
    unfold logPotential
    simp only [div_eq_mul_inv]
    exact hD.mul_const π⁻¹
  have h₂ : HasFDerivAt (angleStream s) (π⁻¹ • -(∫ y, angleD s z y)) z := by
    unfold angleStream
    simp only [div_eq_mul_inv]
    exact hA.neg.mul_const π⁻¹
  refine ⟨h₁.differentiableAt,h₂.differentiableAt,?_⟩
  rw [h₁.fderiv,h₂.fderiv]
  simp only [smul_apply,neg_apply,
    ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.integral_apply hj]
  simp [logD,angleD,Transit.dot,integral_neg]

end LocalizedBoundary.HalfPlane
