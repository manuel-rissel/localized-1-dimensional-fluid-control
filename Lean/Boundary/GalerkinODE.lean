module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.GalerkinCutoff

/-!
# The Galerkin equation with square-integrable external forcing

Subtract the primitive of the load, then solve the continuous equation
with truncated drift by Picard–Lindelöf. The energy identity bounds the
maximum of the velocity by a radius independent of the truncation. Taking
that radius for the cutoff gives a solution of the original equation.
-/

@[expose] public section
noncomputable section
namespace FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinProblem

open Set Metric MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {T : ℝ}


omit [InnerProductSpace ℝ W] [CompleteSpace W] in
private theorem cont_L2 {u : ℝ → W} (hu : ContinuousOn u (Icc 0 T)) :
    MemLp u 2 (volume.restrict (Icc 0 T)) :=
  (memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable measurableSet_Icc)).mpr
    (hu.norm.pow 2).integrableOn_Icc

/-- Solve the truncated equation. The primitive shift absorbs the entire
rough term, so no continuous approximation of the load is needed. -/
theorem exists_cutoffSolution (P : VariationalGalerkinProblem W) (hT : 0 ≤ T)
    (hf : MemLp P.forcing 2 (volume.restrict (Icc 0 T))) {R : ℝ} (hr : 0 ≤ R) :
    ∃ u : ℝ → W, ContinuousOn u (Icc 0 T) ∧
      MemLp (fun t => P.load t + P.boundedDrift R (u t)) 2 (volume.restrict (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, u t = P.initial +
        ∫ s in (0:ℝ)..t, P.load s + P.boundedDrift R (u s) := by
  let G (t : ℝ) := ∫ s in (0:ℝ)..t, P.load s
  have hL := load_memLp hf
  have hi : IntegrableOn P.load (Icc 0 T) := hL.integrable (by norm_num)
  have hG : ContinuousOn G (Icc 0 T) := by
    rw [← uIcc_of_le hT] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval hi
  let f (t : ℝ) (x : W) := P.boundedDrift R (x + G t)
  let K : ℝ≥0 := ⟨P.rate R,P.rate_nonneg hr⟩
  let L : ℝ≥0 := ⟨P.bound R,P.bound_nonneg hr⟩
  let a : ℝ≥0 := ⟨P.bound R * T, mul_nonneg (P.bound_nonneg hr) hT⟩
  have hlip := P.boundedDrift_lipschitz hr
  have hPL : IsPicardLindelof f (⟨0, le_rfl, hT⟩ : Icc 0 T) P.initial a 0 L K := by
    constructor
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      simpa only [dist_add_right] using hlip.dist_le_mul (x + G t) (y + G t)
    · intro x _
      exact hlip.continuous.comp_continuousOn (continuousOn_const.add hG)
    · intro t _ x _
      exact P.norm_boundedDrift hr _
    · simp only [NNReal.coe_zero,sub_zero,sub_self,max_eq_left hT]
      exact le_rfl
  obtain ⟨v,hv,hd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hv' : v 0 = P.initial := hv
  have hc : ContinuousOn v (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  let u : ℝ → W := fun t => v t + G t
  have hu : ContinuousOn u (Icc 0 T) := hc.add hG
  have hb : ContinuousOn (fun t => P.boundedDrift R (u t)) (Icc 0 T) :=
    hlip.continuous.comp_continuousOn hu
  refine ⟨u, hu, hL.add (cont_L2 hb), ?_⟩
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hb' := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht.1 (hb.mono hsub)
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set hsub)
  have he : (∫ s in (0:ℝ)..t, P.boundedDrift R (u s)) = v t - v 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.mono hsub) _ hb'
    intro s hs
    exact (hd s (hsub (mem_Icc_of_Ioo hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))
  rw [intervalIntegral.integral_add hi' hb', he,hv']
  change v t + G t = P.initial + (G t + (v t - P.initial))
  abel

/-- The energy rule on any initial subinterval, via the existing Hilbert
chain rule applied to the zero extension of the velocity derivative. -/
theorem energy_primitive {u A : ℝ → W} {x : W}
    (hA : MemLp A 2 (volume.restrict (Icc 0 T)))
    (he : ∀ t ∈ Icc 0 T, u t = x + ∫ s in (0:ℝ)..t, A s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u t‖^2 - ‖x‖^2 = 2 * (∫ s in (0:ℝ)..t, ⟪u s, A s⟫_ℝ) := by
  let B := (Icc 0 T).indicator A
  have hB : MemLp B 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr hA
  let z (s : ℝ) := x + ∫ r in (0:ℝ)..s, B r
  have hz : Continuous z := continuous_const.add <|
    intervalIntegral.continuous_primitive
      (fun _ _ => ((hB.locallyIntegrable (by norm_num)).integrableOn_isCompact
        isCompact_uIcc).intervalIntegrable) 0
  have hzu : EqOn z u (Icc 0 T) := by
    intro s hs
    rw [he s hs]
    apply congrArg (x + ·)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun r hr => indicator_of_mem (Icc_subset_Icc_right hs.2 hr) _
  have h := LocalizedBoundary.EnergyChain.chain ht.1 hz hB
    (cont_L2 (T := t) hz.continuousOn) (Eventually.of_forall (fun s r => by
      simp only [z, add_sub_add_left_eq_sub]))
  have hz0 : z 0 = x := by simp [z]
  rw [hzu ht,hz0] at h
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  dsimp only
  rw [hzu hs', show B s = A s from indicator_of_mem hs' _]


omit [CompleteSpace W] in
theorem pair_integrable {u A : ℝ → W}
    (hu : ContinuousOn u (Icc 0 T)) (ha : MemLp A 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn (fun s => ⟪u s,A s⟫_ℝ) (Icc 0 T) := by
  have h := cont_L2 hu
  refine (h.norm.integrable_mul ha.norm).mono'
    (h.aestronglyMeasurable.inner ha.aestronglyMeasurable) ?_
  filter_upwards with s
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm (u s) (A s)

/-- A bound for a trajectory whose drift contributes nonpositive power.
Apply the energy identity at a point of maximum norm. -/
theorem bound_of_power {u A : ℝ → W} {x : W} {g : ℝ → ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (ha : MemLp A 2 (volume.restrict (Icc 0 T)))
    (he : ∀ t ∈ Icc 0 T, u t = x + ∫ s in (0:ℝ)..t, A s)
    (hg : IntervalIntegrable g volume 0 T) (hg0 : ∀ s, 0 ≤ g s)
    (hp : ∀ s ∈ Icc 0 T, ⟪u s,A s⟫_ℝ ≤ g s * ‖u s‖)
    (r : ℝ) (hr : r ∈ Icc 0 T) :
    ‖u r‖ ≤ ‖x‖ + 2 * (∫ s in (0:ℝ)..T, g s) := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hu.norm
  have hm' : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ ‖u t‖ := isMaxOn_iff.mp hm
  apply (hm' r hr).trans
  have h0 := he 0 ⟨le_rfl,hT⟩
  simp only [intervalIntegral.integral_same,add_zero] at h0
  have hx := hm' 0 ⟨le_rfl,hT⟩
  rw [h0] at hx
  rcases (norm_nonneg (u t)).eq_or_lt with h | h
  · rw [← h]
    exact add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hT fun s _ => hg0 s))
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((pair_integrable hu ha).mono_set hsub)
  have hgi := hg.mono_set (c := 0) (d := t) (by
    rwa [uIcc_of_le ht.1,uIcc_of_le hT])
  have hle := intervalIntegral.integral_mono_on ht.1 hi (hgi.mul_const ‖u t‖) (fun s hs =>
    (hp s (hsub hs)).trans (mul_le_mul_of_nonneg_left (hm' s (hsub hs)) (hg0 _)))
  rw [intervalIntegral.integral_mul_const] at hle
  have hgt := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall hg0) hg
  have hpow := hle.trans (mul_le_mul_of_nonneg_right hgt h.le)
  apply le_of_mul_le_mul_right _ h
  linarith only [energy_primitive ha he ht, hpow,
    mul_le_mul_of_nonneg_left hx (norm_nonneg x)]

theorem drift_power (P : VariationalGalerkinProblem W) (x : W) :
    ⟪x, P.drift x⟫_ℝ = -P.system.diffusion x x := by
  rw [real_inner_comm, drift,InnerProductSpace.toDual_symm_apply]
  simp only [sub_apply,neg_apply]
  linarith only [P.system.convection_skew x x x]

theorem load_power (P : VariationalGalerkinProblem W) (s : ℝ) (x : W) :
    ⟪x, P.load s⟫_ℝ = P.forcing s x := by
  rw [real_inner_comm,load,InnerProductSpace.toDual_symm_apply]

theorem cutoff_power (P : VariationalGalerkinProblem W) (R s : ℝ) (x : W) :
    ⟪x, P.load s + P.boundedDrift R x⟫_ℝ ≤ ‖P.forcing s‖ * ‖x‖ := by
  rw [inner_add_right,load_power,boundedDrift,real_inner_smul_right,drift_power]
  apply (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (cut_nonneg R x)
      (neg_nonpos.mpr (P.system.diffusion_nonneg x)))).trans
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (P.forcing s).le_opNorm x)

/-- Integrated energy equality, including the work of the prescribed force. -/
theorem energy_of_equation (P : VariationalGalerkinProblem W)
    (hf : MemLp P.forcing 2 (volume.restrict (Icc 0 T))) {u : ℝ → W}
    (hu : ContinuousOn u (Icc 0 T))
    (ha : MemLp (fun t => P.rhs t (u t)) 2 (volume.restrict (Icc 0 T)))
    (he : ∀ t ∈ Icc 0 T, u t = P.initial + ∫ s in (0:ℝ)..t, P.rhs s (u s))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖u t‖^2 + 2 * (∫ s in (0:ℝ)..t, P.system.diffusion (u s) (u s)) =
      ‖P.initial‖^2 + 2 * (∫ s in (0:ℝ)..t, P.forcing s (u s)) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((pair_integrable hu (load_memLp hf)).mono_set hsub)
  simp only [load_power] at hi
  have hd : ContinuousOn (fun s => P.system.diffusion (u s) (u s)) (Icc 0 T) :=
    (P.system.diffusion.continuous.comp_continuousOn hu).clm_apply hu
  have hid := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht.1 (hd.mono hsub)
  have h := energy_primitive ha he ht
  simp only [rhs_split,inner_add_right,load_power,drift_power,← sub_eq_add_neg] at h
  rw [intervalIntegral.integral_sub hi hid] at h
  linarith only [h]

/-- Integral formulation appropriate for an external forcing in time L². -/
structure EnergySolution (P : VariationalGalerkinProblem W) (T : ℝ) where
  u : ℝ → W
  continuous : ContinuousOn u (Icc 0 T)
  regular : MemLp (fun t => P.rhs t (u t)) 2 (volume.restrict (Icc 0 T))
  initial : u 0 = P.initial
  equation : ∀ t ∈ Icc 0 T, u t = P.initial + ∫ s in (0:ℝ)..t, P.rhs s (u s)
  balance : ∀ t ∈ Icc 0 T, ‖u t‖^2 +
    2 * (∫ s in (0:ℝ)..t, P.system.diffusion (u s) (u s)) =
      ‖P.initial‖^2 + 2 * (∫ s in (0:ℝ)..t, P.forcing s (u s))
  bound : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ ‖P.initial‖ + 2 * (∫ s in (0:ℝ)..T, ‖P.forcing s‖)

/-- Global existence without time continuity of the data or coercivity of
the diffusion. In particular, the load can act on the undamped modes. -/
theorem exists_energySolution (P : VariationalGalerkinProblem W) (hT : 0 ≤ T)
    (hf : MemLp P.forcing 2 (volume.restrict (Icc 0 T))) :
    Nonempty (P.EnergySolution T) := by
  let R := ‖P.initial‖ + 2 * (∫ s in (0:ℝ)..T, ‖P.forcing s‖)
  have hr : 0 ≤ R := add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _)))
  obtain ⟨u,hu,ha,he⟩ := P.exists_cutoffSolution hT hf hr
  have hgi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (hf.norm.integrable (by norm_num))
  have hbound : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R := bound_of_power hT hu ha he hgi
    (fun _ => norm_nonneg _) (fun _ _ => P.cutoff_power _ _ _)
  have hsame (s : ℝ) (hs : s ∈ Icc 0 T) :
      P.load s + P.boundedDrift R (u s) = P.rhs s (u s) := by
    rw [rhs_split,boundedDrift,cut_one (hbound s hs),one_smul]
  have ha' : MemLp (fun s => P.rhs s (u s)) 2 (volume.restrict (Icc 0 T)) := by
    apply ha.ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hsame s hs
  have he' : ∀ t ∈ Icc 0 T, u t = P.initial + ∫ s in (0:ℝ)..t, P.rhs s (u s) := by
    intro t ht
    rw [he t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => hsame s (Icc_subset_Icc_right ht.2 hs)
  refine ⟨⟨u,hu,ha',?_,he',P.energy_of_equation hf hu ha' he',hbound⟩⟩
  simpa only [intervalIntegral.integral_same,add_zero] using he' 0 ⟨le_rfl,hT⟩

end FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinProblem
