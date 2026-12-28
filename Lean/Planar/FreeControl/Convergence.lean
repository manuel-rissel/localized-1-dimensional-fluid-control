module

public import Planar.FreeControl.Equivalence

/-! # Time-uniform convergence and the space-time energy norm -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω
variable {z y : ℝ → Scalar Ω} {W V A B : ℝ → H Ω} {f a : ℝ → ℝ}
  {z₀ y₀ : Scalar Ω} {M R K C : ℝ}
variable {L P : ℝ → Scalar Ω →L[ℝ] H Ω}
variable {ι : Type*} {l : Filter ι} {L' : ι → ℝ → Scalar Ω →L[ℝ] H Ω}
  {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω} {z₀' : ι → Scalar Ω}
variable {Q : Type*} [TopologicalSpace Q] {q : Q} {p : ι → Q}

section
variable {E : Type*} [NormedAddCommGroup E]
  {u v : ℝ → E} {u' v' : ι → ℝ → E}

theorem joint_limit {a : Q → ℝ → E}
    (h : Continuous (fun z : Q × ℝ => a z.1 z.2)) (hp : Tendsto p l (𝓝 q)) :
    TendstoUniformlyOn (fun i => a (p i)) (a q) l (Icc 0 T) := by
  let g : C(Q × Icc (0:ℝ) T,E) :=
    ⟨fun z => a z.1 z.2, h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp ((g.curry.continuous.tendsto q).comp hp)

def L2limit (T : ℝ) (l : Filter ι) (u' : ι → ℝ → E) (u : ℝ → E) : Prop :=
  Tendsto (fun i => ∫ r in Icc 0 T, ‖u' i r-u r‖^2) l (𝓝 0)

theorem l2_uniform (hu : ContinuousOn u (Icc 0 T))
    (hv : ∀ i, ContinuousOn (u' i) (Icc 0 T)) (h : TendstoUniformlyOn u' u l (Icc 0 T)) :
    L2limit T l u' u := by
  obtain ⟨δ,hδ,hd⟩ := uniform_majorant hu hv h
  have ht : Tendsto (fun i => ∫ _ in Icc (0:ℝ) T, (δ i)^2) l (𝓝 0) := by
    simp only [setIntegral_const,smul_eq_mul]
    simpa using (hδ.pow 2).const_mul (volume.real (Icc (0:ℝ) T))
  refine squeeze_zero (fun i => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) ht
  apply integral_mono_ae (((hv i).sub hu).norm.pow 2 |>.integrableOn_compact isCompact_Icc)
    (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact pow_le_pow_left₀ (norm_nonneg _) (hd i t ht) 2

theorem L2limit.add (h : L2limit T l u' u) (k : L2limit T l v' v)
    (hu : MemLp u 2 τ) (hu' : ∀ i, MemLp (u' i) 2 τ)
    (hv : MemLp v 2 τ) (hv' : ∀ i, MemLp (v' i) 2 τ) :
    L2limit T l (fun i => u' i + v' i) (u+v) := by
  unfold L2limit at *
  have ht : Tendsto (fun i => 2 * (∫ r in Icc 0 T, ‖u' i r-u r‖^2) +
      2 * (∫ r in Icc 0 T, ‖v' i r-v r‖^2)) l (𝓝 0) := by
    simpa using (h.const_mul 2).add (k.const_mul 2)
  refine squeeze_zero (fun i => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) ht
  have h₁ : Integrable (fun t => ‖u' i t-u t‖^2) τ :=
    ((hu' i).sub hu).integrable_norm_pow (by norm_num)
  have h₂ : Integrable (fun t => ‖v' i t-v t‖^2) τ :=
    ((hv' i).sub hv).integrable_norm_pow (by norm_num)
  have h₃ := ((hu' i).add (hv' i)).sub (hu.add hv)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h₁.const_mul _)
    (h₂.const_mul _)]
  apply integral_mono (h₃.integrable_norm_pow (by norm_num)) ((h₁.const_mul _).add (h₂.const_mul _))
  intro t
  simp only [Pi.add_apply,Pi.sub_apply,add_sub_add_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
    linarith only [sq_nonneg (‖u' i t-u t‖-‖v' i t-v t‖)])
end

theorem L2limit.turn (h : L2limit T l F' F) :
    L2limit T l (fun i t => turnField Ω (F' i t)) (fun t => turnField Ω (F t)) := by
  simpa only [L2limit,← map_sub,turnField_norm] using h

end Planar.FreeControl
