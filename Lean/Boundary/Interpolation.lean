module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Dirichlet
public import FlowAnalysis.CompactLadyzhenskaya
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The Dirichlet interpolation estimate

The interpolation inequality for smooth tests on the plane passes to
the closure of the test space in the graph norm of the gradient.
This uses convergence in measure and lower semicontinuity of the L⁴ norm.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary

open MeasureTheory Set Filter Spatial
open scoped Topology ENNReal ContDiff

variable {Ω : Set Plane}

/-- The constant reflects the max norm on the source plane and the
Euclidean norm on gradient vectors. -/
def ladyConstant : ℝ := 2 * (FlowAnalysis.CompactLadyzhenskaya.constant : ℝ)

theorem ladyConstant_nonneg : 0 ≤ ladyConstant := by
  unfold ladyConstant
  positivity

theorem differential_le_gradient (f : Plane → ℝ) (x : Plane) :
    ‖fderiv ℝ f x‖ ≤ 2 * ‖gradient f x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
    ext <;> simp
  conv_lhs =>
    rw [hv, map_add, map_smul, map_smul, ← gradient_zero, ← gradient_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add
    (mul_le_mul (norm_fst_le v) (PiLp.norm_apply_le (gradient f x) 0)
      (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le v) (PiLp.norm_apply_le (gradient f x) 1)
      (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

private theorem eLpNorm_supported {V : Type*} [NormedAddCommGroup V] {f : Plane → V}
    (hs : tsupport f ⊆ Ω) (p : ℝ≥0∞) :
    eLpNorm f p volume ≤ eLpNorm f p (volume.restrict Ω) := by
  calc
    _ = eLpNorm ((tsupport f).indicator f) p volume := by
      rw [indicator_eq_self.mpr (subset_tsupport f)]
    _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport f).measurableSet
    _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)

private theorem ofReal_sqrt_of_sq_le {x : ℝ≥0∞} {y : ℝ} (hx : x ≠ ⊤)
    (h : x.toReal ^ 2 ≤ y) : x ≤ ENNReal.ofReal (Real.sqrt y) := by
  rw [← ENNReal.ofReal_toReal hx]
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le h)

set_option maxHeartbeats 600000 in
theorem smoothLady (q : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) q)
    (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    eLpNorm q 4 (volume.restrict Ω) ≤ ENNReal.ofReal
      (Real.sqrt (ladyConstant * (eLpNorm q 2 (volume.restrict Ω)).toReal *
        ‖gradTest Ω q h k‖)) := by
  have h4 : MemLp q 4 (volume.restrict Ω) := h.continuous.memLp_of_hasCompactSupport k
  have h2 : MemLp q 2 (volume.restrict Ω) := h.continuous.memLp_of_hasCompactSupport k
  have hg : MemLp (gradient q) 2 (volume.restrict Ω) :=
    (continuous_gradient h).memLp_of_hasCompactSupport (compact_gradient k)
  have hd : eLpNorm (fderiv ℝ q) 2 volume ≤
      ENNReal.ofReal 2 * eLpNorm (gradient q) 2 (volume.restrict Ω) :=
    (eLpNorm_supported ((tsupport_fderiv_subset ℝ).trans hs) 2).trans
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (h.continuous_fderiv (by simp)).aestronglyMeasurable
        (Eventually.of_forall (differential_le_gradient q)) 2)
  have hq := FlowAnalysis.CompactLadyzhenskaya.scalar q (h.of_le (by simp)) k
  have hi := hq.trans (mul_le_mul' (mul_le_mul' le_rfl (eLpNorm_supported hs 2)) hd)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top h2.eLpNorm_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)) hi
  rw [← ENNReal.toReal_rpow, Real.rpow_two, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by norm_num)] at hr
  have h4v : MemLp q 4 volume := h.continuous.memLp_of_hasCompactSupport k
  have hm : eLpNorm q 4 (volume.restrict Ω) ≤ eLpNorm q 4 volume :=
    eLpNorm_mono_measure q Measure.restrict_le_self
  have hb := pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono h4v.eLpNorm_ne_top hm) 2
  unfold gradTest ofTest ladyConstant
  rw [Lp.norm_toLp]
  apply ofReal_sqrt_of_sq_le h4.eLpNorm_ne_top
  exact hb.trans (hr.trans_eq (by ring))

theorem test_lady (u : TestSpace Ω) :
    eLpNorm ⇑u.val 4 (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt (ladyConstant * ‖u.val‖ * ‖testGrad Ω u‖)) := by
  obtain ⟨h, k, hs, he⟩ := representative_represents u
  rw [Lp.norm_def, ← eLpNorm_congr_ae he, ← eLpNorm_congr_ae he]
  exact smoothLady _ h k hs

theorem Spatial.DirichletGraph.bound {z : Scalar Ω} {G : H Ω} (h : DirichletGraph z G) :
    eLpNorm ⇑z 4 (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt (ladyConstant * ‖z‖ * ‖G‖)) := by
  obtain ⟨u,hu,hg⟩ := h
  have ht := ENNReal.tendsto_ofReal (((hu.norm.const_mul ladyConstant).mul hg.norm).sqrt)
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  refine eLpNorm_le_of_tendstoInMeasure ?_ (tendstoInMeasure_of_tendsto_Lp hu)
    (fun n => Lp.aestronglyMeasurable _)
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with n hn
  exact (test_lady (u n)).trans hn.le

theorem Spatial.DirichletGraph.memLp {z : Scalar Ω} {G : H Ω} (h : DirichletGraph z G) :
    MemLp ⇑z 4 (volume.restrict Ω) :=
  h.bound.trans_lt ENNReal.ofReal_lt_top

/-- Spatial L⁴ norm, evaluated on a scalar in L². -/
def scalarFour (z : Scalar Ω) : ℝ := (eLpNorm ⇑z 4 (volume.restrict Ω)).toReal

theorem Spatial.DirichletGraph.lady {z : Scalar Ω} {G : H Ω} (h : DirichletGraph z G) :
    scalarFour z ^ 4 ≤ ladyConstant ^ 2 * ‖z‖^2 * ‖G‖^2 := by
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.bound
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hb
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg hb 4).trans_eq ?_
  have hc := ladyConstant_nonneg
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  ring

theorem scalarFour_aestronglyMeasurable {μ : Measure ℝ} {z : ℝ → Scalar Ω}
    (h : AEStronglyMeasurable z μ) : AEStronglyMeasurable (scalarFour ∘ z) μ := by
  let : MeasurableSpace (Scalar Ω) := borel _
  let : BorelSpace (Scalar Ω) := ⟨rfl⟩
  have hl : LowerSemicontinuous (fun u : Scalar Ω => eLpNorm ⇑u 4 (volume.restrict Ω)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    apply IsSeqClosed.isClosed
    intro x p hx hp
    exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hx)
      (tendstoInMeasure_of_tendsto_Lp hp) (fun n => Lp.aestronglyMeasurable _)
  exact (hl.measurable.ennreal_toReal.comp_aemeasurable h.aemeasurable).aestronglyMeasurable

end LocalizedBoundary
