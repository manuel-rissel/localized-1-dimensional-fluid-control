module
public import SingleControl.UniformPeriodicData
public import Planar.PeriodicData.Control

/-! # Common pulses and physical forcing budgets -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T R B M t d a b c l L : ℝ} {x y z : X} {F G : ℝ → L2}
variable {ι : Type} [Fintype ι] {W : ι → X} {u v : ℝ → ι → ℝ → ℝ}
  {f g : Family l L R T}

def drive (F : ℝ → L2) (W : ι → X) (u : ι → ℝ → ℝ) (t : ℝ) : L2 :=
  F t + ∑ i, u i t • view (W i)

theorem Input.of_lp (h : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (F t)) : Input T F := by
  refine ⟨⟨h.aestronglyMeasurable,Eventually.of_forall fun t => SobolevNorm.memHs_zero _,?_⟩,hr⟩
  simp only [SobolevNorm.hsNorm_zero,ordinaryL2Norm,mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).const_mul _

theorem load_continuous (W : ι → X) (hu : Commands a b u) :
    Continuous (fun z : ℝ × ℝ => ∑ i, u z.1 i z.2 • view (W i)) := by
  simpa only [zero_add] using hu.load (fun i => view (W i)) 0

private theorem sum_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] L2) (hA : ∀ x, Velocity (A x)) (W : ι → E) (c : ι → ℝ) :
    IsReal (∑ i, c i • A (W i)) := by
  have h := (hA (∑ i, c i • W i)).1
  simpa only [map_sum,map_smul] using h

theorem drive_mem (q : Parameters l L R T) (W : ι → X) (hu : Commands a b u) (α : ℝ) :
    Input T (drive q.F W (u α)) := by
  have hc : Continuous (fun t => ∑ i, u α i t • view (W i)) :=
    (load_continuous W hu).comp ((continuous_const (y := α)).prodMk continuous_id)
  have he : MemLp (fun t => ∑ i, u α i t • view (W i)) 2 (volume.restrict (Icc 0 T)) :=
    hc.continuousOn.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  apply Input.of_lp (q.input.lp.add he)
  filter_upwards [q.input.real] with t ht
  apply Planar.PeriodicData.real_add ht
  exact sum_real view velocity_view W (fun i => u α i t)

theorem cost_le (hf : Input T F) (hg : Input T G) (hT : 0 ≤ T)
    (hB : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ ‖F t‖ + B) :
    cost T G ≤ 2 * (cost T F + T * B^2) := by
  have hi : IntegrableOn (fun _ : ℝ => B^2) (Icc 0 T) := continuous_const.integrableOn_Icc
  have he : (∫ _ in Icc (0:ℝ) T, B^2) = T * B^2 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  unfold cost
  rw [← he,← integral_add hf.integrable hi,← integral_const_mul]
  apply integral_mono_ae hg.integrable ((hf.integrable.add hi).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply (pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2).trans
  rw [Pi.add_apply]
  linarith only [sq_nonneg (‖F t‖ - B)]

theorem drive_bound (W : ι → X) (hu : Commands a b u) (hT : 0 ≤ T) (M R : ℝ) :
    ∃ B : ℝ, ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters l L R T,
      cost T (drive q.F W (u α)) ≤ B := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-M) M ×ˢ Icc 0 T) (load_continuous W hu).continuousOn
  refine ⟨2 * ((R/period)^2 + T * C^2),fun α hα q => ?_⟩
  refine (cost_le q.input (drive_mem q W hu α) hT (B := C) ?_).trans
    (mul_le_mul_of_nonneg_left (add_le_add q.bound le_rfl) zero_le_two)
  intro t ht
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hC (α,t) ⟨abs_le.mp hα,ht⟩))

end SingleControl.UniformPeriodic
