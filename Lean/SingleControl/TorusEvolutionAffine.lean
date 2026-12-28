module
public import Mathlib.MeasureTheory.Function.L2Space
public import PDE.Analysis.MeasureTheory.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Translation, dilation and restriction of square-integrable paths -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter
open scoped Topology
variable {E : Type} [NormedAddCommGroup E]
  {a b s c : ℝ}

abbrev Path (E : Type) [NormedAddCommGroup E] (a b : ℝ) :=
  Lp E 2 (volume.restrict (Icc a b))

abbrev Global (E : Type) [NormedAddCommGroup E] := Lp E 2 (volume : Measure ℝ)

theorem dist_sq {μ : Measure ℝ} (f g : Lp E 2 μ) :
    dist f g ^ 2 = ∫ t, ‖f t - g t‖ ^ 2 ∂μ := by
  rw [dist_eq_norm,Lp.norm_sq_eq_integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with t ht
  rw [ht,Pi.sub_apply]

def extend (f : Path E a b) : Global E :=
  ((memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp f)).toLp _

theorem extend_ae (f : Path E a b) :
    ⇑(extend f) =ᵐ[volume] (Icc a b).indicator f := MemLp.coeFn_toLp _

theorem extend_isometry : Isometry (extend (a := a) (b := b) (E := E)) := by
  apply Isometry.of_dist_eq
  intro f g
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq,dist_sq,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [extend_ae f,extend_ae g] with t hf hg
  rw [hf,hg]
  by_cases h : t ∈ Icc a b <;> simp [h]

theorem affine_qmp (s : ℝ) (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (fun t => s+c*t) volume volume :=
  (measurePreserving_add_left volume s).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume hc.ne')

theorem affine_mem (s : ℝ) (hc : 0 < c) {f : ℝ → E} (hf : MemLp f 2 volume) :
    MemLp (fun t => f (s+c*t)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving (affine_qmp s hc))).mpr ?_
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  exact (hi.comp_add_left s).comp_mul_left' hc.ne'

def sample (a b s c : ℝ) (hc : 0 < c) (f : Global E) : Path E a b :=
  ((affine_mem s hc (Lp.memLp f)).mono_measure (Measure.restrict_le_self
    (s := Icc a b) (μ := volume))).toLp _

theorem sample_ae (a b s : ℝ) (hc : 0 < c) (f : Global E) :
    ⇑(sample a b s c hc f) =ᵐ[volume.restrict (Icc a b)] fun t => f (s+c*t) :=
  MemLp.coeFn_toLp _

theorem sample_bound (a b s : ℝ) (hc : 0 < c) (f g : Global E) :
    dist (sample a b s c hc f) (sample a b s c hc g) ≤ Real.sqrt c⁻¹ * dist f g := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_sq,mul_pow,Real.sq_sqrt (by positivity),dist_sq]
  let w := fun t => ‖f t - g t‖^2
  have h := affine_mem s hc ((Lp.memLp f).sub (Lp.memLp g))
  have hi : Integrable (fun t => w (s+c*t)) volume :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  refine le_trans ?_ ((setIntegral_le_integral hi (Eventually.of_forall
    fun t => sq_nonneg _) (s := Icc a b)).trans ?_)
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [sample_ae a b s hc f,sample_ae a b s hc g] with t hf hg
    rw [hf,hg]
  · rw [Measure.integral_comp_mul_left (fun t => w (s+t)) c,integral_add_left_eq_self,
      abs_of_pos (inv_pos.mpr hc),smul_eq_mul]

end SingleControl.TorusEvolution
