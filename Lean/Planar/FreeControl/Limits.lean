module

public import Planar.FreeControl.Stability

/-! # Convergent data in the uniform and energy norms -/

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

section
variable {E : Type*} [NormedAddCommGroup E] {u : ℝ → E} {v : ι → ℝ → E}

/-- An explicit vanishing majorant for a uniform limit on the closed
time interval. This form also works for inputs without a continuous
representative outside the interval. -/
theorem uniform_majorant (hu : ContinuousOn u (Icc 0 T))
    (hv : ∀ i, ContinuousOn (v i) (Icc 0 T)) (h : TendstoUniformlyOn v u l (Icc 0 T)) :
    ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ i, ∀ t ∈ Icc 0 T, ‖v i t - u t‖ ≤ δ i := by
  let g (i : ι) : C(Icc (0:ℝ) T,E) :=
    ⟨fun t => v i t - u t,continuousOn_iff_continuous_domRestrict.mp ((hv i).sub hu)⟩
  refine ⟨fun i => ‖g i‖,?_,fun i t ht => (g i).norm_coe_le_norm ⟨t,ht⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ hε] with i hi
  rw [dist_zero_right,norm_norm]
  apply (ContinuousMap.norm_lt_iff _ hε).mpr
  intro t
  change ‖v i t - u t‖ < ε
  rw [← dist_eq_norm,dist_comm]
  exact hi t t.property

theorem norm_bound (hu : ContinuousOn u (Icc 0 T))
    (h : TendstoUniformlyOn v u l (Icc 0 T)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖v i t‖ ≤ C := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ⟨|M|+1,by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ one_pos] with i hi t ht
  have hs := hi t ht
  rw [dist_comm,dist_eq_norm] at hs
  exact (norm_le_norm_sub_add (v i t) (u t)).trans (by linarith [hM t ht,le_abs_self M])

theorem uniform_of_square {d : ι → ℝ} (hd : Tendsto d l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖v i t-u t‖^2 ≤ d i) :
    TendstoUniformlyOn v u l (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h,hd.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with i hi he t ht
  rw [dist_comm,dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hi t ht).trans_lt he)

end

/-- Both force and operator may vary. The latter multiplies only the
fixed reference solution in the residual. -/
theorem residual_limit (q : Reduced dom ν T P G y₀ y V)
    (hp : ContinuousOn P (Icc 0 T)) (hl : ∀ i, ContinuousOn (L' i) (Icc 0 T))
    (hg : MemLp G 2 τ) (hf : ∀ i, MemLp (F' i) 2 τ)
    (hL : TendstoUniformlyOn L' P l (Icc 0 T))
    (hF : Tendsto (fun i => ∫ r in Icc 0 T, ‖F' i r-G r‖^2) l (𝓝 0)) :
    Tendsto (fun i => ∫ r in Icc 0 T, ‖residual (F' i) G (L' i) P y r‖^2) l (𝓝 0) := by
  obtain ⟨δ,hδ,h⟩ := uniform_majorant hp hl hL
  have hy : IntegrableOn (fun t => ‖y t‖^2) (Icc 0 T) :=
    (q.path.continuous.norm.pow 2).integrableOn_compact isCompact_Icc
  have ht : Tendsto (fun i => 2 * (∫ r in Icc 0 T, ‖F' i r-G r‖^2) +
      2 * (δ i)^2 * (∫ r in Icc 0 T, ‖y r‖^2)) l (𝓝 0) := by
    simpa using (hF.const_mul 2).add (((hδ.pow 2).const_mul 2).mul_const
      (∫ r in Icc 0 T, ‖y r‖^2))
  refine squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun _ => sq_nonneg _) ?_ ht
  filter_upwards with i
  have h₁ : Integrable (fun t => ‖F' i t-G t‖^2) τ :=
    ((hf i).sub hg).integrable_norm_pow (by norm_num)
  have h₂ := residual_mem (hf i) hg (hl i) hp q.path.continuous
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h₁.const_mul _)
    (hy.const_mul _)]
  apply integral_mono_ae (h₂.integrable_norm_pow (by norm_num))
    ((h₁.const_mul _).add (hy.const_mul _))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hb := ((L' i t-P t).le_opNorm (y t)).trans
    (mul_le_mul_of_nonneg_right (h i t ht) (norm_nonneg _))
  have he := (norm_add_le (F' i t-G t) ((L' i t-P t) (y t))).trans (add_le_add le_rfl hb)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (‖F' i t-G t‖-δ i*‖y t‖)])

/-- Continuity of the solution map into Cₜ L² and L²ₜ H¹₀ for arbitrary
simultaneous changes of the initial datum and the two loads. -/
theorem Reduced.tendsto (q : Reduced dom ν T P G y₀ y V) (hν : 0 < ν) (hT : 0 ≤ T)
    (p : ∀ i, Reduced dom ν T (L' i) (F' i) (z₀' i) (z' i) (W' i))
    (hp : ContinuousOn P (Icc 0 T)) (hl : ∀ i, ContinuousOn (L' i) (Icc 0 T))
    (hg : MemLp G 2 τ) (hf : ∀ i, MemLp (F' i) 2 τ)
    (hz : Tendsto z₀' l (𝓝 y₀)) (hL : TendstoUniformlyOn L' P l (Icc 0 T))
    (hF : Tendsto (fun i => ∫ r in Icc 0 T, ‖F' i r-G r‖^2) l (𝓝 0)) :
    TendstoUniformlyOn z' y l (Icc 0 T) ∧
      Tendsto (fun i => ∫ r in Icc 0 T, ‖W' i r-V r‖^2) l (𝓝 0) := by
  obtain ⟨M,_,hM⟩ := norm_bound hp hL
  obtain ⟨C,_,he⟩ := q.estimate hν M
  have hr := residual_limit q hp hl hg hf hL hF
  let d (i : ι) := C * (‖z₀' i-y₀‖^2 +
     (3*ν⁻¹) * ∫ r in Icc 0 T, ‖residual (F' i) G (L' i) P y r‖^2)
  have hd : Tendsto d l (𝓝 0) := by
    simpa [d] using (((hz.sub (tendsto_const_nhds (x := y₀))).norm.pow 2).add
      (hr.const_mul (3*ν⁻¹))).const_mul C
  have hb : ∀ᶠ i in l, ∀ t ∈ Icc 0 T,
      ‖z' i t-y t‖^2 + ν * (∫ r in Icc 0 t, ‖W' i r-V r‖^2) ≤ d i :=
    hM.mono fun i hi => he (p i) hi (residual_mem (hf i) hg (hl i) hp q.path.continuous)
  constructor
  · apply uniform_of_square hd
    filter_upwards [hb] with i hi t ht
    exact (le_add_of_nonneg_right (mul_nonneg hν.le
      (integral_nonneg fun _ => sq_nonneg _))).trans (hi t ht)
  have hd' : Tendsto (fun i => d i / ν) l (𝓝 0) := by simpa using hd.div_const ν
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hd'
  filter_upwards [hb] with i hi
  exact (le_div_iff₀' hν).mpr ((le_add_of_nonneg_left (sq_nonneg _)).trans
    (hi T (right_mem_Icc.mpr hT)))

end Planar.FreeControl
