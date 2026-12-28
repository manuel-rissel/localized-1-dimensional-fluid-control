module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Coast
public import FlowAnalysis.SmoothEvolutionLimit
public import FlowAnalysis.SmoothLimitDivergence
public import FlowAnalysis.PhysicalSmoothRhsContinuity
public import FlowAnalysis.LinearizedVorticityOperator
public import FlowAnalysis.PhysicalAffineReference
public import FlowAnalysis.HydrodynamicError

/-!
# The moving-background affine limit from small viscosities

A uniform L² Cauchy estimate and bounds in every spatial Sobolev norm
supply a single smooth limit. The linearized Euler drift converges by
the mixed product estimate with two derivatives to spare. The rescaled
Navier–Stokes remainder vanishes uniformly. At each endpoint the limit
is continued by its affine tangent, yielding genuine two-sided derivatives.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalQuadratic CoreTransportSobolev ViscousProfiles
open PhysicalDriftLipschitz PhysicalPulseBounds SobolevProductEstimates
open LinearizedVorticityOperator PhysicalSmoothRhsContinuity
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 850000

variable {h ν : ℝ} {Y : ℝ → SmoothField}

namespace AffineLimit

/-- The affine velocity derivative, represented by a single smooth field. -/
def flow (ν : ℝ) (y v : SmoothField) : SmoothField :=
  (-ν) • PhysicalAffineReference.laplacian y - mixed y v

theorem realize_flow (n : ℕ) (ν : ℝ) (y v : SmoothField) :
    realize n (flow ν y v) =
      (-ν) • viscousSobolev n y (smooth _) (periodic _) -
      projectedMixed n y v (smooth _) (smooth _) (periodic _) (periodic _) := by
  rw [flow,map_sub,map_smul,realize_mixed]
  rfl

theorem flow_as_drift (n : ℕ) (ν : ℝ) (y v : SmoothField) :
    realize n (flow ν y v) = SmoothFreeEvolution.rhs n ν (y+v) -
      SmoothFreeEvolution.rhs n ν v - SmoothFreeEvolution.rhs n 0 y := by
  have hm : selfConvection n (y+v : SmoothField) (smooth _) (periodic _) =
      selfConvection n y (smooth _) (periodic _) +
      projectedMixed n y v (smooth _) (smooth _) (periodic _) (periodic _) +
      selfConvection n v (smooth _) (periodic _) :=
    selfConvection_add n y v (smooth _) (smooth _) (periodic _) (periodic _)
  have hv : viscousSobolev n (y+v : SmoothField) (smooth _) (periodic _) =
      viscousSobolev n y (smooth _) (periodic _) + viscousSobolev n v (smooth _) (periodic _) :=
    viscousSobolev_add n y v (smooth _) (smooth _) (periodic _) (periodic _)
  unfold SmoothFreeEvolution.rhs
  rw [realize_flow,hm,hv,smul_add,neg_zero,zero_smul]
  abel

theorem continuous_flow (n : ℕ) (hν : 0 ≤ ν) (hY : Background h Y)
    (W : ℝ → SmoothField)
    (hW : ContinuousOn (fun t => realize (n+2) (W t)) (Icc (0:ℝ) h)) :
    ContinuousOn (fun t => realize n (flow ν (Y t) (W t))) (Icc (0:ℝ) h) := by
  have hy : ContinuousOn (fun t => realize (n+2) (Y t)) (Icc (0:ℝ) h) :=
    hY.cont _
  simp only [flow_as_drift]
  exact ((free_continuousOn n hν (fun t => Y t + W t)
    (by simp only [map_add]; exact hy.add hW)).sub
      (free_continuousOn n hν W hW)).sub (free_continuousOn n le_rfl Y hy)

theorem flow_lipschitz (n : ℕ) (ν : ℝ) (y v w : SmoothField) :
    ‖realize n (flow ν y v) - realize n (flow ν y w)‖ ≤
      2 * transportConstant n * ‖realize (n+2) y‖ * ‖realize (n+2) (w-v)‖ := by
  have he : realize n (flow ν y v) - realize n (flow ν y w) =
      projectedMixed n y (w-v : SmoothField) (smooth _) (smooth _) (periodic _) (periodic _) := by
    rw [realize_flow,realize_flow,sub_sub_sub_cancel_left]
    exact (HydrodynamicError.projectedMixed_sub_right n y w v (smooth _) (smooth _) (smooth _)
      (periodic _) (periodic _) (periodic _)).symm
  rw [he]
  exact norm_projectedMixed_le n y (w-v : SmoothField) (smooth _) (smooth _)
    (periodic _) (periodic _)

/-- Uniform convergence of all right-hand sides in the original, unscaled norm. -/
theorem drift_limit (n : ℕ) (hν : 0 ≤ ν) (hh : 0 < h) (hY : Background h Y)
    (V : ℕ → ℝ → SmoothField) (W : ℝ → SmoothField)
    {M : ℝ}
    (hb : ∀ k t, t ∈ Icc (0:ℝ) h → ‖realize (n+2) (V k t)‖ ≤ M)
    (hw : TendstoUniformlyOn (fun k t => realize (n+2) (V k t))
      (fun t => realize (n+2) (W t)) atTop (Icc (0:ℝ) h)) :
    TendstoUniformlyOn (fun k t => realize n (flow ν (Y t) (V k t)) +
      ((k:ℝ)+1)⁻¹ • SmoothFreeEvolution.rhs n ν (V k t))
      (fun t => realize n (flow ν (Y t) (W t))) atTop (Icc (0:ℝ) h) := by
  have hy : ContinuousOn (fun t => realize (n+2) (Y t)) (Icc (0:ℝ) h) :=
    hY.cont _
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hB₀ := (norm_nonneg _).trans (hB 0 (left_mem_Icc.mpr hh.le))
  let C := 2 * transportConstant n * B
  have htr := transportConstant_nonneg n
  have hC : 0 ≤ C := by unfold C; positivity
  let R := residualConstant n ν M
  have ht : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹ * R) atTop (𝓝 0) := by
    simpa only [one_div,zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const R
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)),
    Metric.tendstoUniformlyOn_iff.mp hw _ (show 0 < ε / (2*(C+1)) by positivity)] with k hk hk'
  intro t ht'
  have hv : ‖realize (n+2) (W t-V k t)‖ < ε / (2*(C+1)) := by
    simpa only [map_sub,dist_eq_norm] using hk' t ht'
  have hv' : C * ‖realize (n+2) (W t-V k t)‖ < ε/2 := by
    have := (lt_div_iff₀ (show 0<2*(C+1) by positivity)).mp hv
    linarith [norm_nonneg (realize (n+2) (W t-V k t))]
  have hv'' : ‖realize n (flow ν (Y t) (V k t)) - realize n (flow ν (Y t) (W t))‖ < ε/2 := by
    apply (flow_lipschitz n ν _ _ _).trans_lt
    refine lt_of_le_of_lt ?_ hv'
    unfold C
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB t ht') (by positivity)) (norm_nonneg _)
  have he : ‖((k:ℝ)+1)⁻¹ • SmoothFreeEvolution.rhs n ν (V k t)‖ < ε/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ((k:ℝ)+1)⁻¹)]
    exact (mul_le_mul_of_nonneg_left (rhs_norm_le n hν _ (hb k t ht'))
      (by positivity)).trans_lt hk
  rw [dist_comm,dist_eq_norm,add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- A curve differentiated on a closed interval admits a common smooth
field extension with the prescribed derivative at both boundary points. -/
theorem extend (hh : 0 < h) (W D : ℝ → SmoothField)
    (hd : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) h,
      HasDerivWithinAt (fun s => realize n (W s)) (realize n (D t)) (Icc 0 h) t) :
    ∃ Z : ℝ → SmoothField, EqOn Z W (Icc 0 h) ∧ ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) h,
      HasDerivAt (fun s => realize n (Z s)) (realize n (D t)) t := by
  let L : ℝ → ℝ → SmoothField := fun x t => W x + (t-x) • D x
  let Z : ℝ → SmoothField := fun t => if t < 0 then L 0 t else if h < t then L h t else W t
  have hi : EqOn Z W (Icc 0 h) := by
    intro t ht
    simp only [Z,not_lt.mpr ht.1,not_lt.mpr ht.2,ite_false]
  have hl : EqOn Z (L 0) (Iic 0) := by
    intro t ht
    rcases lt_or_eq_of_le ht with lt | rfl
    · simp only [Z,lt,ite_true]
    · rw [hi (left_mem_Icc.mpr hh.le)]
      simp only [L,sub_self,zero_smul,add_zero]
  have hr : EqOn Z (L h) (Ici h) := by
    intro t ht
    rcases lt_or_eq_of_le ht with lt | rfl
    · simp only [Z,not_lt.mpr (hh.le.trans lt.le),lt,ite_true,ite_false]
    · rw [hi (right_mem_Icc.mpr hh.le)]
      simp only [L,sub_self,zero_smul,add_zero]
  refine ⟨Z,hi,?_⟩
  intro n t ht
  have hin := (hd n t ht).congr_of_mem (fun _ hu => congrArg (realize n) (hi hu)) ht
  have hline (x : ℝ) :
      HasDerivAt (fun s => realize n (L x s)) (realize n (D x)) x := by
    simpa only [L,map_add,map_smul,zero_add,one_smul,id_eq] using
      (hasDerivAt_const x (realize n (W x))).fun_add
        (((hasDerivAt_id' x).sub_const x).smul_const (realize n (D x)))
  rcases ht.1.eq_or_lt with rfl | ht₀
  · have hleft := (hline 0).hasDerivWithinAt.congr_of_mem
      (fun _ hu => congrArg (realize n) (hl hu)) (show (0:ℝ) ∈ Iic 0 from le_rfl)
    have H := hleft.union (hin.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hh))
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at H
  rcases ht.2.eq_or_lt with rfl | hth
  · have hright := (hline t).hasDerivWithinAt.congr_of_mem
      (fun _ hu => congrArg (realize n) (hr hu)) (show t ∈ Ici t from le_rfl)
    have H := (hin.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hh)).union hright
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at H
  exact hin.hasDerivAt (Icc_mem_nhds ht₀ hth)

end AffineLimit

open AffineLimit

/-- The affine evolution is constructed from the spatially smooth
perturbation sequence. No affine solution is assumed in this passage. -/
theorem of_limit (hν : 0 ≤ ν) (hh : 0 < h) (hY : Background h Y)
    (u : SmoothField) (V : ℕ → ℝ → SmoothField)
    (hinit : ∀ k, V k 0 = u)
    (hsol : ∀ k, ∀ t ∈ Icc (0:ℝ) h, V k t ∈ solenoidalFields)
    (hc : UniformCauchySeqOn (fun k t => (realize 0 (V k t)).val) atTop (Icc (0:ℝ) h))
    (hbound : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ k t, t ∈ Icc (0:ℝ) h → ‖realize n (V k t)‖ ≤ M)
    (hd : ∀ k, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) h, HasDerivWithinAt (fun s => realize n (V k s))
      ((-ν) • viscousSobolev n (Y t) (smooth _) (periodic _) -
        projectedMixed n (Y t) (V k t) (smooth _) (smooth _) (periodic _) (periodic _) +
        ((k:ℝ)+1)⁻¹ • SmoothFreeEvolution.rhs n ν (V k t)) (Icc 0 h) t) :
    ∃ W : ℝ → SmoothField, Affine ν h Y W ∧ W 0 = u := by
  obtain ⟨W,hW⟩ := SmoothSobolevLimit.exists_smooth_limit V hc hbound
  have hinitW : W 0 = u := by
    apply realize_injective 0
    refine tendsto_nhds_unique ((hW 0).tendsto_at (left_mem_Icc.mpr hh.le)) ?_
    simp only [hinit]
    exact tendsto_const_nhds
  have hsolW : ∀ t ∈ Icc (0:ℝ) h, W t ∈ solenoidalFields :=
    SmoothSobolevLimit.divergence_of_uniform_limit V W (hW 0) hsol
  have hcont (n : ℕ) : ContinuousOn (fun s => realize n (W s)) (Icc 0 h) :=
    (hW n).continuousOn (Eventually.of_forall
      (fun k t ht => (hd k n t ht).continuousWithinAt)).frequently
  have hdiff : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) h, HasDerivWithinAt (fun s => realize n (W s))
      (realize n (flow ν (Y t) (W t))) (Icc 0 h) t := by
    intro n t ht
    let : CompleteSpace (Sobolev (n:ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg n)
    obtain ⟨M,_,hb⟩ := hbound (n+2)
    have hlim := drift_limit n hν hh hY V W hb (hW (n+2))
    refine ClosedIntervalDerivativeLimit.hasDerivWithinAt_limit hh.le
      (continuous_flow n hν hY W (hcont (n+2))) ?_
      (fun _ hs => (hW n).tendsto_at hs) hlim ht
    exact Eventually.of_forall fun k s hs => by
      rw [realize_flow]
      exact hd k n s hs
  obtain ⟨Z,hz,hzd⟩ := AffineLimit.extend hh W (fun t => flow ν (Y t) (W t)) hdiff
  refine ⟨Z,⟨fun t ht => by rw [hz ht]; exact hsolW t ht,?_⟩,
    (hz (left_mem_Icc.mpr hh.le)).trans hinitW⟩
  intro n t ht
  rw [hz ht,← realize_flow]
  exact hzd n t ht

end ControlFoundations.ScalarForcing.Coast
