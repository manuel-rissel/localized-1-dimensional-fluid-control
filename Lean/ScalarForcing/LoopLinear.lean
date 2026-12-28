module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.LoopPath

/-!
# Explicit transport along the periodic Euler orbit

An impulse in the initial direction is inserted at Euler time s. When
the two composites have zero projected mixed convection, the propagated
impulse is the rotated initial field plus the elapsed time times the
tangent to the Euler orbit. The tangent equation follows by differentiating
the stationarity identity in Sobolev spaces of two higher orders.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic MixedLinearity SobolevProductEstimates
open PhysicalMean AdjointMean RotationEquations
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 750000

variable {a : ℝ}

theorem mixed_flip (n : ℕ) (u v : SmoothField) :
    mixed n u v = mixed n v u :=
  projectedMixed_comm n u v (smooth _) (smooth _) (periodic _) (periodic _)

theorem mixed_expand (n : ℕ) (u v w : SmoothField) :
    mixed n (u+v) w = mixed n u w + mixed n v w :=
  projectedMixed_add_left n u v w (smooth _) (smooth _) (smooth _) (periodic _)
    (periodic _) (periodic _)

theorem mixed_scale (n : ℕ) (u v : SmoothField) (r : ℝ) :
    mixed n u (r • v) = r • mixed n u v :=
  projectedMixed_smul_right n u v (smooth _) (smooth _) (periodic _) (periodic _) r

theorem mixed_diagonal_zero (n : ℕ) (u : SmoothField)
    (hu : selfConvection n u (smooth _) (periodic _) = 0) :
    mixed n u u = 0 := by
  have he : mixed n u u =
      selfConvection n u (smooth _) (periodic _) +
      selfConvection n u (smooth _) (periodic _) :=
    projectedMixed_eq_transport_add n u u (smooth _) (smooth _) (periodic _) (periodic _)
  rw [he,hu,add_zero]

theorem rotF_diagonal (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (t : ℝ) :
    mixed n (rotF ha t) (rotF ha t) = 0 :=
  mixed_diagonal_zero n _ (rotF_stationary ha hs n t)

/-- The mixed nonlinearity is continuous on smooth arguments measured
in two higher Sobolev orders. -/
theorem mixed_limit {ι : Type*} {l : Filter ι} (n : ℕ) {u v : ι → SmoothField}
    {x y : SmoothField} (hu : Tendsto (fun i => realize (n+2) (u i)) l (𝓝 (realize (n+2) x)))
    (hv : Tendsto (fun i => realize (n+2) (v i)) l (𝓝 (realize (n+2) y))) :
    Tendsto (fun i => mixed n (u i) (v i)) l (𝓝 (mixed n x y)) := by
  let C := 2 * transportConstant n
  let f := fun i => C * ‖realize (n+2) (u i)‖ * ‖realize (n+2) (v i) - realize (n+2) y‖
  let g := fun i => C * ‖realize (n+2) y‖ * ‖realize (n+2) (u i) - realize (n+2) x‖
  have hf : Tendsto f l (𝓝 0) := by
    simpa only [f,mul_zero] using
      ((hu.norm.const_mul C).mul (tendsto_iff_norm_sub_tendsto_zero.mp hv))
  have hg : Tendsto g l (𝓝 0) := by
    simpa only [g,mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (C * ‖realize (n+2) y‖))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (show Tendsto (fun i => f i + g i) l (𝓝 0)
    from by simpa only [add_zero] using hf.add hg)
  intro i
  have h (U V : SmoothField) :
      ‖mixed n U V‖ ≤ C * ‖realize (n+2) U‖ * ‖realize (n+2) V‖ :=
    norm_projectedMixed_le n U V (smooth _) (smooth _) (periodic _) (periodic _)
  rw [show mixed n (u i) (v i) - mixed n x y =
    mixed n (u i) (v i - y) + mixed n y (u i - x) by
      rw [mixed_sub,mixed_sub,mixed_flip n y (u i),mixed_flip n y x]; abel]
  apply (norm_add_le _ _).trans
  exact add_le_add (by simpa only [map_sub,f] using h (u i) (v i-y))
    (by simpa only [map_sub,g] using h y (u i-x))

theorem mixed_deriv (n : ℕ) (U : SmoothField) {F : ℝ → SmoothField}
    {D : SmoothField} {t : ℝ}
    (hd : HasDerivAt (fun r => realize (n+2) (F r)) (realize (n+2) D) t) :
    HasDerivAt (fun r => mixed n U (F r)) (mixed n U D) t := by
  let Q : ℝ → SmoothField := fun r => (r-t)⁻¹ • (F r - F t)
  have hQ : Tendsto (fun r => realize (n+2) (Q r)) (𝓝[≠] t) (𝓝 (realize (n+2) D)) := by
    simpa only [funext (slope_def_module _ t),Q,map_smul,map_sub] using hd.tendsto_slope
  apply hasDerivAt_iff_tendsto_slope.mpr
  simpa only [funext (slope_def_module _ t),Q,mixed_scale,mixed_sub] using
    (mixed_limit (u := fun _ => U) (x := U) n tendsto_const_nhds hQ)

/-- Differentiating the vanishing self-interaction of a stationary family.
The symmetric difference identity uses no differentiability of the
nonlinear operator at a fixed Sobolev order. -/
theorem stationary_tangent (n : ℕ) {F : ℝ → SmoothField} {D : SmoothField} {t : ℝ}
    (hd : HasDerivAt (fun r => realize (n+2) (F r)) (realize (n+2) D) t)
    (hs : ∀ r, mixed n (F r) (F r) = 0) :
    mixed n (F t) D = 0 := by
  let Q : ℝ → SmoothField := fun r => (r-t)⁻¹ • (F r - F t)
  have hQ : Tendsto (fun r => realize (n+2) (Q r)) (𝓝[≠] t) (𝓝 (realize (n+2) D)) := by
    simpa only [funext (slope_def_module _ t),Q,map_smul,map_sub] using hd.tendsto_slope
  have hF : Tendsto (fun r => realize (n+2) (F r + F t)) (𝓝[≠] t)
      (𝓝 (realize (n+2) (F t + F t))) := by
    simp only [map_add]
    exact (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  have h0 : Tendsto (fun r => mixed n (F r + F t) (Q r)) (𝓝[≠] t) (𝓝 0) := by
    have he (r : ℝ) : mixed n (F r + F t) (Q r) = 0 := by
      unfold Q; rw [mixed_scale,mixed_expand,mixed_sub,mixed_sub,hs r,hs t,
        mixed_flip n (F t) (F r),zero_sub,sub_zero,neg_add_cancel,smul_zero]
    simp only [he]
    exact tendsto_const_nhds
  have he := tendsto_nhds_unique (mixed_limit n hF hQ) h0
  rw [mixed_expand,← two_smul ℝ] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

/-- The derivative of the angle tangent is computed by differentiating
the fixed-background operator at two higher Sobolev orders. -/
theorem rotD_deriv (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => realize n (rotD ha r))
      (-mixed n (rotW ha t) (rotD ha t)) t := by
  have hz := stationary_tangent n (rotF_deriv ha hs (n+2) t) (rotF_diagonal ha hs n)
  simp only [realize_rotD,rotW,mixed_expand,hz,add_zero]
  exact (mixed_deriv n (Profiles.profile ha 0) (rotF_deriv ha hs (n+2) t)).neg

theorem rotW_shift_deriv (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (θ t : ℝ) :
    HasDerivAt (fun r => realize n (rotW ha (θ+r)))
      (-selfConvection n (rotW ha (θ+t)) (smooth _) (periodic _)) t := by
  simpa only [Function.comp_def,one_smul] using
    (rotW_deriv ha hs n (θ+t)).scomp t ((hasDerivAt_id' t).const_add θ)

def insertion (ha : 0 < a) (θ s h : ℝ) : SmoothField :=
  rotW ha (θ+h) + h • rotD ha (θ+s+h)

@[simp] theorem insertion_zero (ha : 0 < a) (θ s : ℝ) :
    insertion ha θ s 0 = rotW ha θ := by
  rw [insertion,zero_smul,add_zero,add_zero]

theorem insertion_terminal (ha : 0 < a) (θ s : ℝ) :
    insertion ha θ s (2*Real.pi-s) =
    rotW ha (θ + (2*Real.pi-s)) + (2*Real.pi-s) • rotD ha θ := by
  rw [insertion,show θ+s+(2*Real.pi-s) = θ+2*Real.pi by ring,rotD_periodic ha θ]

theorem insertion_solenoidal (ha : 0 < a) (θ s h : ℝ) :
    insertion ha θ s h ∈ solenoidalFields :=
  solenoidalFields.add_mem (rotW_solenoidal _ _)
    (solenoidalFields.smul_mem _ (rotD_solenoidal _ _))

theorem insertion_mean_zero (ha : 0 < a) (θ s h : ℝ) :
    physicalMean (insertion ha θ s h) = 0 := by
  change average (insertion ha θ s h) = 0
  rw [insertion,map_add,map_smul,show average (rotW ha (θ+h)) = 0 from rotW_mean_zero ha _,
    show average (rotD ha (θ+s+h)) = 0 from rotD_mean_zero ha _,smul_zero,add_zero]

private theorem insertion_rhs (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (θ s h : ℝ)
    (hsep : mixed n (rotF ha (θ+s+h)) (rotF ha (θ+h)) = 0) :
    -mixed n (rotW ha (θ+s+h)) (rotW ha (θ+h)) =
      realize n (rotD ha (θ+h)) + realize n (rotD ha (θ+s+h)) := by
  have hz := mixed_diagonal_zero n (Profiles.profile ha 0) (Stationarity.profile_stationary n ha hs 0)
  rw [rotW,rotW,mixed_expand,mixed_add,mixed_add,hz,hsep,zero_add,add_zero,
    mixed_flip n (rotF ha (θ+s+h)),realize_rotD,realize_rotD,neg_add]

/-- The exact variation from a pulse at time s, after elapsed time h. -/
theorem insertion_deriv (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (θ s h : ℝ)
    (hsep : mixed n (rotF ha (θ+s+h)) (rotF ha (θ+h)) = 0) :
    HasDerivAt (fun r => realize n (insertion ha θ s r))
      (-mixed n (rotW ha (θ+s+h)) (insertion ha θ s h)) h := by
  have hw := (rotW_tangent ha hs n (θ+h)).scomp h ((hasDerivAt_id' h).const_add θ)
  have hd := (rotD_deriv ha hs n (θ+s+h)).scomp h ((hasDerivAt_id' h).const_add (θ+s))
  have he := hw.fun_add ((hasDerivAt_id' h).fun_smul hd)
  simp only [Function.comp_def,one_smul,smul_neg] at he
  simp only [insertion,map_add,map_smul,mixed_add,mixed_scale,neg_add,
    insertion_rhs ha hs n θ s h hsep]
  convert he using 1
  abel

end ControlFoundations.ScalarForcing
