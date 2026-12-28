module
public import SingleControl.AppendixWallUniform
public import SingleControl.JointWallNorm

/-! # Continuous integration of compact families of smooth time signals -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E]
  {T : ℝ} {g : S → ℝ → E} {G : S → Lp E 2 (time T)}

theorem into_time (h : Continuous (fun z : S × ℝ => g z.1 z.2))
    (he : ∀ k, ⇑(G k) =ᵐ[time T] g k) : Continuous G := by
  let F : C(S × Icc 0 T,E) := ⟨fun z => g z.1 z.2.val,
    h.comp (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  let D := (memLp_const (μ := time T) (p := 2) (1:ℝ)).toLp _
  have hd : ⇑D =ᵐ[time T] fun _ => (1:ℝ) := (memLp_const _).coeFn_toLp
  apply continuous_iff_continuousAt.mpr
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (F.curry.continuous.tendsto j)
  have ht' : Tendsto (fun k => ‖F.curry k - F.curry j‖ * ‖D‖) (𝓝 j) (𝓝 0) := by
    simpa using ht.mul_const ‖D‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht'
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he k,he j,Lp.coeFn_sub (G k) (G j),hd,ae_restrict_mem measurableSet_Icc]
    with t hk hj hh h₁ hm
  rw [hh,Pi.sub_apply,hk,hj,h₁,norm_one,mul_one]
  exact (F.curry k - F.curry j).norm_coe_le_norm ⟨t,hm⟩

theorem time_sample (T : ℝ) (h : Continuous (fun z : S × ℝ => g z.1 z.2)) :
    ∃ G : S → Lp E 2 (time T), Continuous G ∧ ∀ k, ⇑(G k) =ᵐ[time T] g k := by
  have hc (k) : Continuous (g k) := h.comp (continuous_const.prodMk continuous_id)
  have hm (k) : MemLp (g k) 2 (time T) :=
    (hc k).continuousOn.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  exact ⟨_,into_time h (G := fun k => (hm k).toLp _) (fun k => (hm k).coeFn_toLp),
    fun k => (hm k).coeFn_toLp⟩

end SingleControl.AppendixWall
