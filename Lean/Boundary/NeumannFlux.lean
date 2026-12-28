module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.NeumannOuter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Recovery of the flux from the logarithmic representation

The primitive of the conjugate kernel is the arctangent. Its bounded
jump recovers the integrated flux before differentiating on the wall.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set MeasureTheory Spatial Filter Real
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {H ψ : Plane → ℝ}
  {s : ℝ → ℝ}

def angle (s : ℝ → ℝ) (a b y : ℝ) := flux y * arctan ((a-s y)/b)

lemma angle_int (hs : Continuous s) (a b : ℝ) : Integrable (angle s a b) := by
  have hf := flux_continuous
  have hc : Continuous (angle s a b) := hf.mul
    (continuous_arctan.comp ((continuous_const.sub hs).div_const b))
  apply hc.integrable_of_hasCompactSupport
  exact HasCompactSupport.mul_right (f' := fun y => arctan ((a-s y)/b)) flux_compact

lemma angle_deriv (hs : Continuous s) (a b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun t => ∫ y, angle s t b y) (-(∫ y, slope s a b 0 1 y)) a := by
  rw [← integral_neg]
  let G := fun t y => -slope s t b 0 1 y
  have hd (y t : ℝ) : HasDerivAt (fun r => angle s r b y) (G t y) t := by
    apply (((((hasDerivAt_id' t).sub_const (s y)).div_const b).arctan).const_mul
      (flux y)).congr_deriv
    unfold G slope
    have hn : 0 < (s y-t)^2+b^2 := by positivity
    field_simp
    ring
  have hf := flux_continuous.measurable
  have hm : Measurable (G a) := by unfold G slope; fun_prop
  have hk := flux_integrable.abs.mul_const ((|(0:ℝ)|+|(1:ℝ)|)/b)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => angle s t b) (F' := G) univ_mem
    (Eventually.of_forall (fun t => (angle_int hs t b).aestronglyMeasurable))
    (angle_int hs a b) hm.aestronglyMeasurable
    (Eventually.of_forall (fun y t _ => by
      dsimp [G]; rw [abs_neg]; exact slope_bound s t b 0 1 y b hb le_rfl)) hk
    (Eventually.of_forall (fun y t _ => hd y t))).2

omit spatialPair in
lemma atan_limit_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (fun b => arctan (a/b)) (𝓝[>] 0) (𝓝 (π/2)) := by
  simp only [div_eq_mul_inv]
  exact (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop ha)

omit spatialPair in
lemma atan_limit_neg {a : ℝ} (ha : a < 0) :
    Tendsto (fun b => arctan (a/b)) (𝓝[>] 0) (𝓝 (-(π/2))) := by
  simpa [neg_div] using (atan_limit_pos (neg_pos.mpr ha)).const_mul (-1)

lemma angle_jump (hs : Continuous s) (hm : StrictMonoOn s (Icc 0 5))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 5) :
    Tendsto (fun b => (∫ y, angle s (s t) b y) - ∫ y, angle s (s 0) b y)
      (𝓝[>] 0) (𝓝 (π * ∫ y in (0:ℝ)..t, flux y)) := by
  let f := fun b y => angle s (s t) b y - angle s (s 0) b y
  let g := fun y => π * (Ioc (0:ℝ) t).indicator flux y
  have hlim : ∀ᵐ y : ℝ, Tendsto (fun b => f b y) (𝓝[>] 0) (𝓝 (g y)) := by
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ t from ae_iff.mpr (by simp)] with y hy
    by_cases h : y ∈ gates
    · have hym := band h
      have hyn : y ∈ Icc (0:ℝ) 5 := by constructor <;> linarith [hym.1,hym.2]
      have hp : 0 < y := by linarith [hym.1]
      have h₀ := atan_limit_neg (sub_neg.mpr (hm (by norm_num) hyn hp))
      rcases hy.lt_or_gt with hl|hl
      · have h₁ := atan_limit_pos (sub_pos.mpr (hm hyn (Ioo_subset_Icc_self ht) hl))
        have h₂ := (h₁.const_mul (flux y)).sub (h₀.const_mul (flux y))
        rw [show g y = flux y * (π / 2) - flux y * -(π/2) by
          simp [g, hp,hl.le]; ring]
        exact h₂
      have h₁ := atan_limit_neg (sub_neg.mpr (hm (Ioo_subset_Icc_self ht) hyn hl))
      have h₂ := (h₁.const_mul (flux y)).sub (h₀.const_mul (flux y))
      simpa [f,angle,g,hp,hl.not_ge] using h₂
    simp [g,f,angle,indicator,off_gates h]
  have hk := flux_integrable.abs.mul_const π
  have hB (b y : ℝ) : ‖f b y‖ ≤ |flux y| * π := by
    have h₀ (z : ℝ) : ‖angle s z b y‖ ≤ |flux y| * (π/2) := by
      rw [angle,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩) (abs_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add (h₀ _) (h₀ _)).trans (by linarith))
  have hl := tendsto_integral_filter_of_dominated_convergence (F := f) _
    (Eventually.of_forall (fun b =>
      ((angle_int hs _ b).sub (angle_int hs _ b)).aestronglyMeasurable))
    (Eventually.of_forall (fun b => Eventually.of_forall (hB b))) hk hlim
  have hg : (∫ y, g y) = π * ∫ y in (0:ℝ)..t, flux y := by
    unfold g
    rw [integral_const_mul,integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le ht.1.le]
  rw [← hg]
  exact hl.congr' (Eventually.of_forall (fun b => integral_sub
    (angle_int hs _ b) (angle_int hs _ b)))


namespace LogChart

variable (d : LogChart c H)

structure Oriented : Prop where
  monotone : StrictMonoOn d.s (Icc 0 5)
  chart : ∀ y ∈ Ioo (0:ℝ) 5, d.F (d.s y,0) = c.ξ y
  conformal : ∀ z ∈ upper, fderiv ℝ d.F z (0,1) =
    Transit.turn (fderiv ℝ d.F z (1,0))
  tangent : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y)

theorem horizontal (h : d.Oriented) (smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (grad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    (b : ℝ) (hb : 0 < b) (a : ℝ) :
    HasDerivAt (fun t => π * ψ (d.F (t,b)) + ∫ y, angle d.s t b y) 0 a := by
  have hF := (d.regular.differentiable (by simp) (a,b)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))
  have hψ := ((smooth.differentiable (by simp) (d.F (a,b))).hasFDerivAt.comp_hasDerivAt
    a hF).const_mul π
  have hd := (d.main_chart.derivative (fun x hx => (grad x hx).differentiableAt) a b hb 0 1).2
  have hx := subset_closure (d.domain.mapsTo (show (a,b) ∈ upper from hb))
  rw [fderiv_comp _ (grad _ hx).differentiableAt (d.regular.differentiable (by simp) _),
    (grad _ hx).fderiv,ContinuousLinearMap.comp_apply,h.conformal _ hb] at hd
  apply (hψ.add (angle_deriv d.labels a b hb)).congr_deriv
  rw [← hd,FlowAnalysis.PhysicalStress.clm_apply_coordinates]
  simp [Transit.dot,Transit.turn,Extension.field]
  ring

theorem stream_wall (h : d.Oriented) (smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (grad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 5) :
    ψ (c.ξ t) = ψ (d.F (d.s 0,0)) - ∫ y in (0:ℝ)..t, flux y := by
  have hp : d.s 0 < d.s t := h.monotone (by norm_num) (Ioo_subset_Icc_self ht) ht.1
  have eq (b : ℝ) (hb : 0 < b) :
      π * ψ (d.F (d.s 0,b)) - π * ψ (d.F (d.s t,b)) =
        (∫ y, angle d.s (d.s t) b y) - ∫ y, angle d.s (d.s 0) b y := by
    have hd := d.horizontal h smooth grad b hb
    obtain ⟨r,_,hr⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hp
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hr.symm).resolve_right (sub_pos.mpr hp).ne')
    linarith
  have hc (r : ℝ) : Tendsto (fun b => π * ψ (d.F (r,b))) (𝓝[>] 0)
      (𝓝 (π * ψ (d.F (r,0)))) := by
    have he : Continuous (fun b => π * ψ (d.F (r,b))) :=
      continuous_const.mul (smooth.continuous.comp
        (d.regular.continuous.comp (continuous_const.prodMk continuous_id)))
    exact he.continuousAt.continuousWithinAt
  have e := tendsto_nhds_unique
    (((hc (d.s 0)).sub (hc (d.s t))).congr' (Eventually.mono
      (show ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin) eq))
    (angle_jump d.labels h.monotone ht)
  rw [h.chart t ht] at e
  apply mul_left_cancel₀ Real.pi_pos.ne'
  rw [mul_sub]
  linarith

theorem flux_trace (h : d.Oriented) (smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (grad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) :
    Transit.dot (c.n y 0,c.n y 1) (Extension.field ψ (c.ξ y)) =
      (c.trace 1 (-(1/4)) y).1 := by
  have hI := intervalIntegral.integral_hasDerivAt_right (flux_continuous.intervalIntegrable 0 y)
    flux_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter flux_continuous.continuousAt
  have hd : HasDerivAt (ψ ∘ c.ξ) (-flux y) y :=
    (hI.const_sub (ψ (d.F (d.s 0,0)))).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hy).mono (fun t ht => d.stream_wall h smooth grad t ht))
  have hξ := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
    (by simp)).hasDerivAt
  have he := ((smooth.differentiable (by simp) (c.ξ y)).hasFDerivAt.comp_hasDerivAt y hξ).unique hd
  have h₀ := congrArg (fun v : Vec => v 0) (h.tangent y hy)
  have h₁ := congrArg (fun v : Vec => v 1) (h.tangent y hy)
  simp [vector] at h₀ h₁
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates,h₀,h₁] at he
  have ht := congrArg Prod.fst (c.trace_times_speed 1 (-(1/4)) y)
  simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at ht
  apply mul_left_cancel₀ (c.rate_pos y).ne'
  rw [ht]
  simp only [flux,smul_eq_mul] at he
  simp [Transit.dot,Extension.field]
  linarith

end LogChart

end LocalizedBoundary.HalfPlane
