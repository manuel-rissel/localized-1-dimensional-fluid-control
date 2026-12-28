module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.GalerkinODE
public import FlowAnalysis.IntegrableCoefficientGronwall
public import PDE.Analysis.MeasureTheory.LpNorm

/-!
# Stability of the forced Galerkin evolution

Testing the equation for the difference leaves a single transport
term. The exponential depends only on the reference trajectory. In
particular it is independent of the norm of the diffusion operator.
The exponent in this finite-system estimate may depend on the dimension.
-/

@[expose] public section
noncomputable section
namespace FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinProblem

open Set Metric MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {T : ℝ}


variable {P Q : VariationalGalerkinProblem W}

theorem EnergySolution.rhs_integrable (u : P.EnergySolution T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => P.rhs s (u.u s)) volume 0 t := by
  have hi : IntegrableOn (fun s => P.rhs s (u.u s)) (Icc 0 T) :=
    u.regular.integrable (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hi.mono_set (Icc_subset_Icc_right ht.2))

/-- The integrated formulation implies the differential equation almost everywhere. -/
theorem EnergySolution.derivative_ae (u : P.EnergySolution T) (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt u.u (P.rhs t (u.u t)) t := by
  have hd := (u.rhs_integrable ⟨hT,le_rfl⟩).ae_hasDerivAt_integral
  rw [uIcc_of_le hT] at hd
  have h₁ : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have h₂ : ∀ᵐ x : ℝ, x ≠ T := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hd,h₁,h₂] with t h h0 ht
  intro ht'
  have hder := (h ht' 0 ⟨le_rfl,hT⟩).const_add P.initial
  apply hder.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne ht'.1 (Ne.symm h0))
    (lt_of_le_of_ne ht'.2 ht)] with s hs using u.equation s hs

/-- Test with any fixed Galerkin vector, including a single mode. -/
theorem EnergySolution.test (u : P.EnergySolution T) (w : W)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪w, u.u t⟫_ℝ = ⟪w, P.initial⟫_ℝ + ∫ s in (0:ℝ)..t,
      -P.system.diffusion (u.u s) w - P.system.convection (u.u s) (u.u s) w + P.forcing s w := by
  have hh := (innerSL ℝ w).intervalIntegral_comp_comm (u.rhs_integrable ht)
  simp only [innerSL_apply_apply] at hh
  rw [u.equation t ht,inner_add_right,← hh]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [real_inner_comm,inner_rhs]

/-- Gronwall comparison at the level of the continuous energy. Only its
integral is differentiated. -/
theorem integral_comparison {e : ℝ → ℝ} {K c : ℝ}
    (hK : 0 ≤ K) (he : ContinuousOn e (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, e t ≤ c + ∫ r in (0:ℝ)..t, K * e r)
    (t : ℝ) (ht : t ∈ Icc 0 T) : e t ≤ Real.exp (K * t) * c := by
  let f (s : ℝ) := c + ∫ r in (0:ℝ)..s, K * e r
  have ht' : ContinuousOn (fun r => K * e r) (Icc 0 t) :=
    continuousOn_const.mul (he.mono (Icc_subset_Icc_right ht.2))
  have hc : ContinuousOn f (Icc 0 t) := by
    rw [← uIcc_of_le ht.1] at ht' ⊢
    exact continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval
        (ht'.integrableOn_compact isCompact_uIcc))
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) (_ : s ∉ (∅ : Finset ℝ)) :
      HasDerivAt f (K * e s) s := by
    apply HasDerivAt.const_add
    apply intervalIntegral.integral_hasDerivAt_right
    · exact ContinuousOn.intervalIntegrable_of_Icc hs.1.le
        (ht'.mono (Icc_subset_Icc_right hs.2.le))
    · exact ⟨Icc 0 t, Icc_mem_nhds hs.1 hs.2, ht'.aestronglyMeasurable measurableSet_Icc⟩
    · exact ht'.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hle := FlowAnalysis.IntegrableCoefficientGronwall.endpoint_le_exp_integral
    ∅ (A := fun _ => K) ht.1 hc hd continuousOn_const.integrableOn_Icc
      (fun _ _ _ => continuousAt_const) (fun s hs _ =>
        mul_le_mul_of_nonneg_left (h s ⟨hs.1.le,hs.2.le.trans ht.2⟩) hK)
  have hf0 : f 0 = c := by simp [f]
  rw [hf0,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t K] at hle
  exact (h t ht).trans hle

/-- Pairing two drifts with the difference removes one transport term. -/
theorem drift_difference_power (P : VariationalGalerkinProblem W) (x y : W) :
    ⟪x-y,P.drift x - P.drift y⟫_ℝ =
      -P.system.diffusion (x-y) (x-y) - P.system.convection (x-y) y (x-y) := by
  rw [real_inner_comm,inner_sub_left,drift,drift,InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply]
  have hskew := P.system.convection_skew x (x-y) (x-y)
  simp only [sub_apply,neg_apply,map_sub] at hskew ⊢
  linarith only [hskew]

theorem rhs_difference_power (hs : P.system = Q.system) (t : ℝ) (x y : W)
    {R : ℝ} (hy : ‖y‖ ≤ R) :
    2 * ⟪x-y, P.rhs t x - Q.rhs t y⟫_ℝ ≤
      ‖P.forcing t - Q.forcing t‖^2 + (1 + 2 * P.system.convectionBound * R) * ‖x-y‖^2 := by
  have hsame : Q.drift y = P.drift y := by rw [drift,drift,hs]
  have he : P.rhs t x - Q.rhs t y = (P.load t - Q.load t) + (P.drift x - P.drift y) := by
    rw [rhs_split,rhs_split,hsame]
    abel
  rw [he,inner_add_right,drift_difference_power]
  have hF := (le_abs_self _).trans (abs_real_inner_le_norm (x-y) (P.load t - Q.load t))
  rw [show ‖P.load t - Q.load t‖ = ‖P.forcing t - Q.forcing t‖ by
    rw [load,load,← map_sub,LinearIsometryEquiv.norm_map]] at hF
  have hC := (P.system.convection (x-y) y).le_opNorm (x-y)
  rw [Real.norm_eq_abs] at hC
  have hC' := (neg_le_abs _).trans <| hC.trans <| mul_le_mul_of_nonneg_right
    ((P.system.convection_norm_le (x-y) y).trans (mul_le_mul_of_nonneg_left hy
      (mul_nonneg P.system.convectionBound_nonneg (norm_nonneg _)))) (norm_nonneg _)
  linarith only [hC',hF,P.system.diffusion_nonneg (x-y),
    sq_nonneg (‖x-y‖ - ‖P.forcing t - Q.forcing t‖)]


/-- Continuous dependence on the initial velocity and on the external
force in the time L² norm. Only the reference velocity needs a bound. -/
theorem EnergySolution.stability (u : P.EnergySolution T) (v : Q.EnergySolution T)
    (hs : P.system = Q.system)
    (hf : MemLp P.forcing 2 (volume.restrict (Icc 0 T)))
    (hg : MemLp Q.forcing 2 (volume.restrict (Icc 0 T)))
    {R : ℝ} (hv : ∀ t ∈ Icc 0 T, ‖v.u t‖ ≤ R)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖u.u t - v.u t‖^2 ≤ Real.exp ((1 + 2 * P.system.convectionBound * R) * t) *
      (‖P.initial - Q.initial‖^2 + ∫ s in (0:ℝ)..T, ‖P.forcing s - Q.forcing s‖^2) := by
  let d (s : ℝ) := u.u s - v.u s
  let A (s : ℝ) := P.rhs s (u.u s) - Q.rhs s (v.u s)
  let K := 1 + 2 * P.system.convectionBound * R
  let g (s : ℝ) := ‖P.forcing s - Q.forcing s‖^2
  have hT := ht.1.trans ht.2
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hv t ht)
    have := P.system.convectionBound_nonneg
    unfold K
    positivity
  have hd : ContinuousOn d (Icc 0 T) := u.continuous.sub v.continuous
  have ha : MemLp A 2 (volume.restrict (Icc 0 T)) := u.regular.sub v.regular
  have he (s : ℝ) (h : s ∈ Icc 0 T) :
      d s = P.initial - Q.initial + ∫ r in (0:ℝ)..s, A r := by
    unfold d A
    rw [u.equation s h,v.equation s h,
      intervalIntegral.integral_sub (u.rhs_integrable h) (v.rhs_integrable h)]
    abel
  have hm := hf.sub hg
  have hi : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
  apply integral_comparison hK (hd.norm.pow 2) _ t ht
  intro s h
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right h.2
  have hp := ((intervalIntegrable_iff_integrableOn_Icc_of_le h.1).mpr
    ((pair_integrable hd ha).mono_set hsub)).const_mul (2:ℝ)
  have hi' := hi.mono_set (c := 0) (d := s) (by rwa [uIcc_of_le h.1,uIcc_of_le hT])
  have hj : IntervalIntegrable (fun r => K * ‖d r‖^2) volume 0 s :=
    ContinuousOn.intervalIntegrable_of_Icc h.1
      (continuousOn_const.mul ((hd.mono hsub).norm.pow 2))
  have hle := intervalIntegral.integral_mono_on h.1 hp (hi'.add hj) (fun r hr =>
    rhs_difference_power hs r (u.u r) (v.u r) (hv r (hsub hr)))
  have hmono : (∫ r in (0:ℝ)..s, g r) ≤ ∫ r in (0:ℝ)..T, g r :=
    intervalIntegral.integral_mono_interval le_rfl h.1 h.2
      (Eventually.of_forall (fun _ => sq_nonneg _)) hi
  change (∫ r in (0:ℝ)..s, 2 * ⟪d r,A r⟫_ℝ) ≤
    ∫ r in (0:ℝ)..s, g r + K * ‖d r‖^2 at hle
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi' hj,
    ← energy_primitive ha he h] at hle
  change ‖d s‖^2 ≤ (‖P.initial - Q.initial‖^2 + ∫ r in (0:ℝ)..T, g r) +
    ∫ r in (0:ℝ)..s, K * ‖d r‖^2
  linarith only [hle,hmono]


/-- The trajectory depends only on the time L² class of the load. -/
theorem EnergySolution.eqOn_of_ae_eq (u : P.EnergySolution T) (v : Q.EnergySolution T)
    (hs : P.system = Q.system) (h0 : P.initial = Q.initial)
    (hf : MemLp P.forcing 2 (volume.restrict (Icc 0 T)))
    (he : P.forcing =ᵐ[volume.restrict (Icc 0 T)] Q.forcing) :
    EqOn u.u v.u (Icc 0 T) := by
  intro t ht
  have h := u.stability v hs hf (hf.ae_eq he) v.bound t ht
  have hz : (∫ r in (0:ℝ)..T, ‖P.forcing r - Q.forcing r‖^2) = 0 := by
    rw [intervalIntegral.integral_of_le (ht.1.trans ht.2),← integral_Icc_eq_integral_Ioc]
    have he' : (fun r => ‖P.forcing r - Q.forcing r‖^2) =ᵐ[volume.restrict (Icc 0 T)]
        fun _ => (0:ℝ) := by
      filter_upwards [he] with r hr
      simp [hr]
    rw [integral_congr_ae he']
    simp
  rw [h0,sub_self,norm_zero,hz] at h
  norm_num at h
  exact sub_eq_zero.mp h

/-- Uniqueness of the Galerkin trajectory with the given force and datum. -/
theorem EnergySolution.unique (u v : P.EnergySolution T)
    (hf : MemLp P.forcing 2 (volume.restrict (Icc 0 T))) : EqOn u.u v.u (Icc 0 T) :=
  u.eqOn_of_ae_eq v rfl rfl hf (EventuallyEq.refl _ _)

/-- Energy and dissipation bounds from a common bound on the initial
projection and on the L¹ norm of the projected forcing. -/
theorem EnergySolution.energy_bounds (u : P.EnergySolution T) (hT : 0 ≤ T)
    (hf : MemLp P.forcing 2 (volume.restrict (Icc 0 T))) {E M : ℝ}
    (hx : ‖P.initial‖ ≤ E) (hM : (∫ s in (0:ℝ)..T, ‖P.forcing s‖) ≤ M) :
    (∀ t ∈ Icc 0 T, ‖u.u t‖ ≤ E + 2 * M) ∧
      (∫ s in (0:ℝ)..T, P.system.diffusion (u.u s) (u.u s)) ≤
        E^2/2 + M * (E + 2*M) := by
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u.u t‖ ≤ E + 2*M :=
    (u.bound t ht).trans (add_le_add hx (mul_le_mul_of_nonneg_left hM (by norm_num)))
  refine ⟨hbound,?_⟩
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (pair_integrable u.continuous (load_memLp hf))
  simp only [load_power] at hi
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (hf.norm.integrable (by norm_num))
  have hw := intervalIntegral.integral_mono_on hT hi (hi'.mul_const (E + 2*M))
    (fun s hs => (le_abs_self _).trans <| (show |P.forcing s (u.u s)| ≤
        ‖P.forcing s‖ * ‖u.u s‖ from by
          simpa only [Real.norm_eq_abs] using (P.forcing s).le_opNorm (u.u s)).trans <|
      mul_le_mul_of_nonneg_left (hbound s hs) (norm_nonneg _))
  rw [intervalIntegral.integral_mul_const] at hw
  have hR := (norm_nonneg _).trans (hbound 0 ⟨le_rfl,hT⟩)
  have hw' := hw.trans (mul_le_mul_of_nonneg_right hM hR)
  have hx' : ‖P.initial‖^2 ≤ E^2 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx)).mpr hx
  linarith only [u.balance T ⟨hT,le_rfl⟩, hw',hx',sq_nonneg ‖u.u T‖]

/-- An L² bound in the exact form used by velocity compactness. The
representative of the observed quantity (for example curl) is arbitrary. -/
theorem EnergySolution.dissipation_L2 {V : Type*} [NormedAddCommGroup V]
    (u : P.EnergySolution T) (hT : 0 ≤ T)
    (hf : MemLp P.forcing 2 (volume.restrict (Icc 0 T))) {E M ν : ℝ}
    (hx : ‖P.initial‖ ≤ E) (hM : (∫ s in (0:ℝ)..T, ‖P.forcing s‖) ≤ M) (hν : 0 < ν)
    (Z : Lp V 2 (volume.restrict (Icc 0 T)))
    (hZ : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      P.system.diffusion (u.u t) (u.u t) = ν * ‖Z t‖^2) :
    ‖Z‖ ≤ √((E^2/2 + M * (E + 2*M))/ν) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hν,mul_comm,Lp.norm_sq_eq_integral_norm_sq,← integral_const_mul]
  have hd := (u.energy_bounds hT hf hx hM).2
  rw [intervalIntegral.integral_of_le hT,← integral_Icc_eq_integral_Ioc] at hd
  exact (integral_congr_ae hZ).symm.le.trans hd

end FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinProblem
