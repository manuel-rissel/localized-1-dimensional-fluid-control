module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedExistence
public import ControlFoundations.ForceCauchy

/-! # Approximation of independent initial velocities and forces on the physical torus -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open PhysicalForcedReference PhysicalObservations RealSmoothSobolev EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {k r : ℕ} {ν T : ℝ} {x : L2} {f : ℝ → L2}

/-- Convergence to an actual Sobolev vector controls both the physical velocity
and the initial states in the norm of the normalized equation. -/
theorem initial_limit (hk : MemHs k x) (w : ℕ → SmoothField)
    (hw : Tendsto (fun n => hsNorm k (physical (w n) - x)) atTop (𝓝 0)) :
    Tendsto (fun n => physical (w n)) atTop (𝓝 x) ∧
      CauchySeq (fun n => realize k (w n)) := by
  obtain ⟨z,rfl⟩ := (SobolevNorm.memHs_iff k _).mp hk
  let y := PeriodRealSobolev.normalize period_pos (k:ℝ) z
  have hlim : Tendsto (fun n => realize k (w n)) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := hw.div_const (period^2)
    rw [zero_div] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    rw [ForceDensity.hs_normalized,mul_div_cancel_left₀ _ (pow_ne_zero 2 period_pos.ne')]
  have he : realization k y = z.val :=
    congrArg Subtype.val (PeriodRealSobolev.rescale_normalize period_pos (k:ℝ) z)
  refine ⟨?_,hlim.cauchySeq⟩
  rw [← he]
  exact (((realization k).continuous.tendsto _).comp hlim).congr'
    (Eventually.of_forall fun n => realization_realize k (w n))

/-- The smooth physical drive belongs to every nonnegative integer order. -/
theorem drive_mem (r : ℕ) (v : Reference (ν / period ^ 2) T) :
    MemL2Hs r T (drive v) := by
  let w := fun t => SobolevObservations.field r (field v.force t)
  have hc : Continuous w :=
    (PeriodRealSobolev.rescale period_pos (r:ℝ)).continuous.comp (field_contDiff v.force r).continuous
  refine ForceBochner.memL2Hs_iff.mpr ⟨w, ?_, Eventually.of_forall
    (fun t => realization_realize r (field v.force t))⟩
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr (hc.norm.pow 2).integrableOn_Icc

/-- Sobolev convergence of the unprojected drives implies energy convergence.
Both statements apply also at order zero. -/
theorem drive_limit (hf : MemL2Hs r T f) (v : ℕ → Reference (ν / period^2) T)
    (hv : Tendsto (fun n => ∫ t in Icc 0 T, hsNorm r (drive (v n) t - f t)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Icc 0 T, ‖drive (v n) t - f t‖ ^ 2) atTop (𝓝 0) := by
  have h := hv.div_const (period^2)
  rw [zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro n
  obtain ⟨w,hw,ew⟩ := ForceBochner.memL2Hs_iff.mp (drive_mem r (v n))
  obtain ⟨z,hz,ez⟩ := ForceBochner.memL2Hs_iff.mp hf
  have he : MemL2Hs r T (fun t => drive (v n) t - f t) :=
    ForceBochner.memL2Hs_iff.mpr ⟨_,hw.sub hz,ew.sub ez⟩
  dsimp only
  rw [← integral_div]
  have hm := memLp_data he
  refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (he.2.2.div_const _) ?_
  filter_upwards [he.2.1] with t ht
  obtain ⟨u,hu⟩ := (SobolevNorm.memHs_iff r _).mp ht
  rw [← hu,ForceBochner.norm_eq,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 period_pos.ne')]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (PeriodRealSobolev.underlying_norm_le period_pos (Nat.cast_nonneg r) u) 2

/-- Independent approximation at orders k and r. The smooth initial states
can have any prescribed mean. No projection is made on the forces. -/
theorem smooth_inputs (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x) (hk : MemHs k x)
    (hf : MemL2Hs r T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ v : ℕ → Reference (ν / period^2) T,
      Tendsto (fun n => hsNorm k (velocity (v n) 0 - x)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t in Icc 0 T, hsNorm r (drive (v n) t - f t)^2) atTop (𝓝 0) := by
  obtain ⟨d,_,hd,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose F _ _ _ _ hH hL using fun n => ForceDensity.approximate hf hr (d n) (hd n)
  obtain ⟨z,rfl⟩ := (SobolevNorm.memHs_iff k _).mp hk
  obtain ⟨b,_,hb,_⟩ := PhysicalObservations.exists_same_mean z.val hx 1 zero_lt_one
  choose w hw _ he using fun n => SobolevObservations.exists_same_mean z hx b hb (d n) (hd n)
  have hw' : Tendsto (fun n => hsNorm k (physical (w n) - SobolevObservations.forget k z)) atTop (𝓝 0) := by
    have h := hlim.const_mul period
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => mul_nonneg period_pos.le (Real.sqrt_nonneg _)) ?_
    intro n
    dsimp only
    rw [← SobolevObservations.forget_field k,
      ← map_sub,SobolevObservations.hsNorm_eq,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (he n).le period_pos.le
  have hsmall : Tendsto (fun n => ∫ t in Icc 0 T, ‖physical (field (F n) t) - f t‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (hL n).le)
  obtain ⟨v,hv₀,hvF,_⟩ := ForcedExistence.of_sequences hν hT (memLp_data hf) w hw
    (initial_limit (SobolevNorm.memHs k z) w hw').1 F hsmall
  refine ⟨v,?_,?_⟩
  · simp only [velocity,hv₀]
    exact hw'
  · simp only [drive,hvF]
    have h := hlim.const_mul (period^2)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (hH n).le)

end Planar.Extras.TorusData
