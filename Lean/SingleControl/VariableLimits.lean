module
public import SingleControl.VariableEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Strong stability at positive viscosity -/
@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {κ μ ν T t : ℝ} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {z y : ℝ → Scalar Ω} {W V : ℝ → H Ω} {z₀ y₀ : Scalar Ω} {M K : ℝ}
  {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

variable {ι : Type*} {l : Filter ι} {L' : ι → ℝ → Scalar Ω →L[ℝ] H Ω}
  {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω} {z₀' : ι → Scalar Ω} {ν' : ι → ℝ}

theorem L2limit.small_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (T : ℝ) (h : Tendsto ν' l (𝓝 ν)) :
    L2limit T l (fun i => (ν-ν' i) • f) 0 := by
  have ha := (((tendsto_const_nhds (x := ν)).sub h).norm.pow 2).mul_const
    (∫ r in Icc 0 T, ‖f r‖^2)
  simpa only [L2limit,Pi.smul_apply,Pi.zero_apply,sub_zero,norm_smul,mul_pow,integral_const_mul,
    sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using ha

theorem L2limit.correct (h : Tendsto ν' l (𝓝 ν)) (hV : MemLp V 2 τ)
    (hg : MemLp G 2 τ) (hf : ∀ i, MemLp (F' i) 2 τ) (hF : L2limit T l F' G) :
    L2limit T l (fun i => F' i + (ν-ν' i) • V) G := by
  have hc : L2limit T l (fun i => (ν-ν' i) • V) 0 := L2limit.small_smul T h
  simpa only [add_zero] using hF.add hc hg hf (MemLp.zero) (fun _ => hV.const_smul _)

theorem Reduced.vary (hv : Tendsto ν' l (𝓝 ν)) (q : Reduced dom ν T P G y₀ y V) (hν : 0 < ν) (hT : 0 ≤ T)
    (p : ∀ i, Reduced dom (ν' i) T (L' i) (F' i) (z₀' i) (z' i) (W' i))
    (hp : ContinuousOn P (Icc 0 T)) (hl : ∀ i, ContinuousOn (L' i) (Icc 0 T))
    (hg : MemLp G 2 τ) (hf : ∀ i, MemLp (F' i) 2 τ)
    (hz : Tendsto z₀' l (𝓝 y₀)) (hL : TendstoUniformlyOn L' P l (Icc 0 T))
    (hF : Tendsto (fun i => ∫ r in Icc 0 T, ‖F' i r-G r‖^2) l (𝓝 0)) :
    TendstoUniformlyOn z' y l (Icc 0 T) ∧
      Tendsto (fun i => ∫ r in Icc 0 T, ‖W' i r-V r‖^2) l (𝓝 0) := by
  obtain ⟨M,_,hM⟩ := norm_bound hp hL
  let κ := ν/2
  have hk : 0 < κ := half_pos hν
  obtain ⟨C,_,he⟩ := q.estimate_viscosity hk M
  let A := fun i => F' i + (ν-ν' i) • V
  have hm (i) : MemLp (A i) 2 τ := (hf i).add (q.path.dissipation.const_smul _)
  have hr := residual_limit q hp hl hg hm hL
    (L2limit.correct hv q.path.dissipation hg hf hF)
  let d (i : ι) := C * (‖z₀' i-y₀‖^2 +
     (3*κ⁻¹) * ∫ r in Icc 0 T, ‖residual (A i) G (L' i) P y r‖^2)
  have hd : Tendsto d l (𝓝 0) := by
    simpa [d] using (((hz.sub (tendsto_const_nhds (x := y₀))).norm.pow 2).add
      (hr.const_mul (3*κ⁻¹))).const_mul C
  have hb : ∀ᶠ i in l, ∀ t ∈ Icc 0 T,
      ‖z' i t-y t‖^2 + κ * (∫ r in Icc 0 t, ‖W' i r-V r‖^2) ≤ d i :=
    (hM.and (hv.eventually (le_mem_nhds (half_lt_self hν)))).mono fun i hi =>
      he (p i) hi.2 hi.1 (residual_mem (hm i) hg (hl i) hp q.path.continuous)
  constructor
  · apply uniform_of_square hd
    filter_upwards [hb] with i hi t ht
    exact (le_add_of_nonneg_right (mul_nonneg hk.le
      (integral_nonneg fun _ => sq_nonneg _))).trans (hi t ht)
  have hd' : Tendsto (fun i => d i / κ) l (𝓝 0) := by simpa using hd.div_const κ
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hd'
  filter_upwards [hb] with i hi
  exact (le_div_iff₀' hk).mpr ((le_add_of_nonneg_left (sq_nonneg _)).trans
    (hi T (right_mem_Icc.mpr hT)))

end Planar.FreeControl

