module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceTensor
public import ControlFoundations.ForceTimeDensity
public import ControlFoundations.SobolevObservations
public import ControlFoundations.ForcedWindow

/-!
# Smooth forces approximating the prescribed force

We work in the physical Sobolev norm. Real Fourier truncations identify
the closed spatial subspace needed for the Bochner approximation.
Finite sums of products produce jointly smooth periodic families whose
time support is compact and contained in the open time interval.
The force may have nonzero average and arbitrary divergence.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForceDensity

open Set Filter MeasureTheory FlowAnalysis Registry
open RealSmoothSobolev PhysicalForcedReference PhysicalObservations
open CanonicalLinearizedProjection (Family)
open SobolevObservations (H)
open scoped Topology ENNReal

attribute [local irreducible] TorusSobolev.HasOrder

variable {r : ℕ} {T : ℝ} {f : ℝ → L2}

def spatial (r : ℕ) : Submodule ℝ (H r) :=
  (SobolevObservations.field r).range.topologicalClosure

def embed (r : ℕ) : SmoothField →ₗ[ℝ] spatial r :=
  (SobolevObservations.field r).codRestrict _ fun v =>
    (SobolevObservations.field r).range.le_topologicalClosure ⟨v,rfl⟩

theorem embed_dense (r : ℕ) : DenseRange (embed r) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hx : (x : H r) ∈ closure ((SobolevObservations.field r).range : Set (H r)) := x.property
  obtain ⟨_,⟨v,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨embed r v,⟨v,rfl⟩,h⟩

theorem mem_spatial {u : H r} (hu : IsReal u.val) : u ∈ spatial r := by
  let z := PeriodRealSobolev.normalize period_pos (r:ℝ) u
  have hr : TorusReal.IsReal z.val := PeriodRoughControlFamilies.normalize_isReal period_pos _ u hu
  have h := RealOrderTargetDensity.smoothApproximation_tendsto_real (r:ℝ) z hr
  have hl := ((PeriodRealSobolev.rescale period_pos (r:ℝ)).continuous.tendsto z).comp h
  rw [← PeriodRealSobolev.rescale_normalize period_pos (r:ℝ) u]
  apply (SobolevObservations.field r).range.isClosed_topologicalClosure.mem_of_tendsto hl
  apply Eventually.of_forall
  intro A
  refine (SobolevObservations.field r).range.le_topologicalClosure
    ⟨RealSobolevDensity.smoothApproximation A z.val,?_⟩
  simp only [Function.comp_apply,RealOrderPhysicalTrajectories.realizeReal_nat]
  rfl

theorem lift (hf : MemL2Hs r T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ v : ℝ → spatial r, MemLp v 2 (volume.restrict (Icc 0 T)) ∧
      (fun t => (v t).val.val) =ᵐ[volume.restrict (Icc 0 T)] f := by
  classical
  obtain ⟨u,hu,he⟩ := ForceBochner.memL2Hs_iff.mp hf
  let μ := volume.restrict (Icc (0:ℝ) T)
  let v : ℝ → spatial r := fun t => if h : u t ∈ spatial r then ⟨u t,h⟩ else 0
  have hev : (fun t => (v t).val) =ᵐ[μ] u := by
    filter_upwards [he,hr] with t ht ht'
    have hm : u t ∈ spatial r := mem_spatial (by rwa [ht])
    have hv : v t = ⟨u t,hm⟩ := by
      unfold v
      erw [dite_eq_left hm]
    exact congrArg (fun w : spatial r => w.val) hv
  have hm : AEStronglyMeasurable v μ := Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
    (hu.aestronglyMeasurable.congr hev.symm)
  refine ⟨v,hu.mono hm ?_,?_⟩
  · filter_upwards [hev] with t ht
    rw [← ht]
    exact le_rfl
  · filter_upwards [hev,he] with t ht ht'
    exact (congrArg (fun w : H r => w.val) ht).trans ht'

def Regular (r : ℕ) (T : ℝ) (w : ℝ → spatial r) : Prop :=
  Continuous w ∧ ∃ F : Family, tsupport (field F) ⊆ Ioo 0 T ∧
    ∀ t, w t = embed r (field F t)

theorem regular_tensor (r : ℕ) (d : ℝ → ℝ) (y : SmoothField)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) (hs : tsupport d ⊆ Ioo 0 T) :
    Regular r T (fun t => d t • embed r y) := by
  let F : Family :=
    ⟨fun t x => d t • (y : Registry.Plane → Registry.Plane) x,
      (hd.comp contDiff_fst).smul ((smooth y).comp contDiff_snd),
      fun t x n => congrArg (fun z => d t • z) (periodic y x n)⟩
  have hF : field F = fun t => d t • y := rfl
  refine ⟨hd.continuous.smul continuous_const,F,?_,?_⟩
  · rw [hF]
    exact (tsupport_smul_subset_left d (fun _ => y)).trans hs
  · intro t
    rw [hF,map_smul]

theorem regular_add (u v : ℝ → spatial r) (hu : Regular r T u) (hv : Regular r T v) :
    Regular r T (u+v) := by
  obtain ⟨hc,F,hs,hF⟩ := hu
  obtain ⟨hc',G,hs',hG⟩ := hv
  let A : Family := ⟨fun t x => F.value t x + G.value t x,F.smooth.add G.smooth,
    fun t x n => congrArg₂ (· + ·) (F.periodic t x n) (G.periodic t x n)⟩
  have hA : field A = field F + field G := rfl
  refine ⟨hc.add hc',A,?_,?_⟩
  · rw [hA]
    exact (tsupport_add _ _).trans (union_subset hs hs')
  · intro t
    rw [hA,Pi.add_apply,hF,hG,Pi.add_apply,map_add]

private theorem continuous_memLp {X : Type*} [NormedAddCommGroup X] {w : ℝ → X} (hc : Continuous w) :
    MemLp w 2 (volume.restrict (Icc 0 T)) := by
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  exact ContinuousOn.integrableOn_compact isCompact_Icc (hc.norm.pow 2).continuousOn

private theorem norm_sq_integral {X : Type*} [NormedAddCommGroup X] {w : ℝ → X} {ε : ℝ}
    (hw : MemLp w 2 (volume.restrict (Icc 0 T))) (hε : 0 < ε)
    (he : eLpNorm w 2 (volume.restrict (Icc 0 T)) ≤ ENNReal.ofReal (Real.sqrt (ε/2))) :
    (∫ t in Icc 0 T, ‖w t‖ ^ 2) < ε := by
  have hh := Real.sqrt_pos.mpr (half_pos hε)
  rw [hw.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff hh.le] at he
  norm_num [Real.rpow_two,← one_div,← Real.sqrt_eq_rpow] at he
  have h := (Real.sqrt_le_iff.mp he).2
  rw [div_pow,Real.sq_sqrt hε.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h.trans_lt (half_lt_self hε)

set_option maxHeartbeats 500000 in
theorem approx_lift {v : ℝ → spatial r} (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℝ → spatial r, MemLp w 2 (volume.restrict (Icc 0 T)) ∧
      (∫ t in Icc 0 T, ‖(v-w) t‖ ^ 2) < ε ∧
      ∃ F : Family, tsupport (field F) ⊆ Ioo 0 T ∧ ∀ t, w t = embed r (field F t) := by
  have hd : ScalarDensity T := fun f hf _ h => ForceTimeDensity.approx f hf h
  have hh := Real.sqrt_pos.mpr (half_pos hε)
  obtain ⟨w,he,hc,hF⟩ := tensor_density hd (embed r) (embed_dense r) (Regular r T)
    (regular_tensor r) regular_add hv (ENNReal.ofReal_pos.mpr hh).ne'
  have hw : MemLp w 2 (volume.restrict (Icc 0 T)) := continuous_memLp hc
  refine ⟨w,hw,?_,hF⟩
  exact norm_sq_integral (hv.sub hw) hε he

/-- The smooth periodic representative has compact temporal support. Both the
physical Sobolev error and its underlying Haar L² error are controlled. -/
theorem approximate (hf : MemL2Hs r T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Family, HasCompactSupport (field F) ∧ tsupport (field F) ⊆ Ioo 0 T ∧
      MemL2Hs r T (fun t => physical (field F t)) ∧
      MemL2Hs r T (fun t => physical (field F t) - f t) ∧
      (∫ t in Icc 0 T, hsNorm r (physical (field F t) - f t) ^ 2) < period^2 * ε ∧
      (∫ t in Icc 0 T, ‖physical (field F t) - f t‖ ^ 2) < ε := by
  obtain ⟨v,hv,he⟩ := lift hf hr
  obtain ⟨w,hw,hd,F,hs,hF⟩ := approx_lift hv ε hε
  have hw' (t : ℝ) : (w t).val.val = physical (field F t) := by
    rw [hF]
    exact realization_realize r _
  let z := fun t => ((w-v) t).val
  have hz : MemLp z 2 (volume.restrict (Icc 0 T)) :=
    (hw.sub hv).continuousLinearMap_comp (spatial r).subtypeL
  have he' : (fun t => (z t).val) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t => physical (field F t) - f t) := by
    filter_upwards [he] with t ht
    change (w t).val.val - (v t).val.val = _
    rw [hw',ht]
    rfl
  have hd' : (∫ t in Icc 0 T, ‖z t‖ ^ 2) < ε := by
    apply lt_of_eq_of_lt _ hd
    apply integral_congr_ae
    filter_upwards [] with t
    change ‖w t - v t‖ ^ 2 = ‖v t - w t‖ ^ 2
    rw [norm_sub_rev]
  refine ⟨F,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self),
    hs,ForceBochner.memL2Hs_iff.mpr ⟨_,hw.continuousLinearMap_comp (spatial r).subtypeL,
      Eventually.of_forall hw'⟩,ForceBochner.memL2Hs_iff.mpr ⟨z,hz,he'⟩,?_,?_⟩
  · apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left hd' (sq_pos_of_pos period_pos))
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he'] with t ht
    rw [← ht,ForceBochner.norm_eq,mul_pow]
  · have hz' : MemLp (fun t => physical (field F t) - f t) 2 (volume.restrict (Icc 0 T)) :=
      (hz.continuousLinearMap_comp (SobolevObservations.forget r)).ae_eq he'
    refine lt_of_le_of_lt (integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm hz'.aestronglyMeasurable).mp hz')
      ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz) ?_) hd'
    filter_upwards [he'] with t ht
    rw [← ht]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (PeriodRealSobolev.underlying_norm_le period_pos (Nat.cast_nonneg r) (z t)) 2

/-- Jointly smooth forces with compact time support, converging at the
full prescribed Sobolev order and in the norm used for energy stability. -/
theorem prescribed_sequence (hf : PrescribedForce r T f) :
    ∃ F : ℕ → Family, (∀ n, HasCompactSupport (field (F n)) ∧
      tsupport (field (F n)) ⊆ Ioo 0 T ∧
      PrescribedForce r T (fun t => physical (field (F n) t)) ∧
      MemL2Hs (max 2 r - 1) T (fun t => physical (field (F n) t) - f t)) ∧
    Tendsto (fun n => ∫ t in Icc 0 T,
      hsNorm (max 2 r - 1) (physical (field (F n) t) - f t) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ t in Icc 0 T, ‖physical (field (F n) t) - f t‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨d,_,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose F hc hs hmem he h₁ h₂ using fun n => approximate hf.1 hf.2 (d n) (hd n)
  have hl : Tendsto (fun n => period^2 * d n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd'.const_mul (period^2)
  refine ⟨F,fun n => ⟨hc n,hs n,⟨hmem n,Eventually.of_forall
    (fun t => ForcedWindow.physical_real (field (F n) t))⟩,he n⟩,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (h₁ n).le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd'
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (h₂ n).le)

theorem sequence (hf : PrescribedForce r T f) :
    ∃ F : ℕ → Family, Tendsto (fun n => ∫ t in Icc 0 T,
      ‖physical (field (F n) t) - f t‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨F,_,_,h⟩ := prescribed_sequence hf
  exact ⟨F,h⟩

end ControlFoundations.ForceDensity
