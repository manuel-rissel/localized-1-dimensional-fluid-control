module

public import Planar.InteriorProof.PropPaths
import PDE.Analysis.MeasureTheory.DominatedLp

/-!
# Physical transport on scalar L²

The pullback along a volume-preserving flow is an isometry. The smooth
compact tests have uniformly bounded pointwise difference quotients, so
dominated convergence gives differentiation in the strong topology.
Density then gives joint continuity for all scalar data.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {ψ : Plane → ℝ}
local notation "μ" => volume.restrict Ω

theorem tests_dense (dom : Domain Ω Γ) : Dense (patchTests Ω Ω : Set (Scalar Ω)) := by
  have hd : (patchTests Ω Ω).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
    intro u hu
    have hz := zero_from_patch_tests dom.isOpen Subset.rfl u fun _ hf =>
      Submodule.inner_left_of_mem_orthogonal hf hu
    apply Lp.ext
    filter_upwards [hz,ae_restrict_mem dom.isOpen.measurableSet,Lp.coeFn_zero ℝ 2 μ]
      with x hx he h0
    exact (hx he).trans h0.symm
  intro f
  change f ∈ (patchTests Ω Ω).topologicalClosure
  rw [hd]
  exact Submodule.mem_top

theorem joint_of_tests (dom : Domain Ω Γ) (P : ℝ → Scalar Ω →L[ℝ] Scalar Ω)
    (hadd : ∀ t s f, P (t+s) f = P t (P s f))
    (hiso : ∀ t f, ‖P t f‖ = ‖f‖)
    (hcont : ∀ f ∈ patchTests Ω Ω, ContinuousAt (fun t => P t f) 0) :
    Continuous (fun z : ℝ × Scalar Ω => P z.1 z.2) := by
  have hd (t : ℝ) (u v : Scalar Ω) : dist (P t u) (P t v) = dist u v := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub,hiso]
  have hs (f : Scalar Ω) (hf : f ∈ patchTests Ω Ω) (s : ℝ) :
      ContinuousAt (fun t => P t f) s := by
    have ht : Tendsto (fun t => t - s) (𝓝 s) (𝓝 0) := by
      simpa [Pi.sub_def] using (continuousAt_id.sub (continuousAt_const (y := s)) :
        ContinuousAt (fun t : ℝ => t - s) s).tendsto
    have h := (P s).continuous.continuousAt.tendsto.comp ((hcont f hf).tendsto.comp ht)
    simpa only [ContinuousAt,Function.comp_def,← hadd,add_zero,add_sub_cancel] using h
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v,hv,hv'⟩ := Metric.dense_iff.mp (tests_dense dom) z.2 (ε/4) (by positivity)
  rw [Metric.mem_ball] at hv
  have h₁ := ((hs v hv' z.1).comp (continuous_fst.continuousAt (x := z))).tendsto
  have h₂ := continuous_snd.continuousAt (x := z)
  filter_upwards [Metric.tendsto_nhds.mp h₁ (ε/4) (by positivity),
    Metric.tendsto_nhds.mp h₂.tendsto (ε/4) (by positivity)] with y h₁' h₂'
  change dist (P y.1 v) (P z.1 v) < ε/4 at h₁'
  refine (dist_triangle4 _ (P y.1 v) (P z.1 v) _).trans_lt ?_
  rw [hd,hd]
  linarith [dist_triangle y.2 z.2 v,dist_comm z.2 v]

def action (g : Extension.Flow (closure Ω) ψ)
    (hm : ∀ t, MeasurePreserving (g.Φ t) μ μ) (t : ℝ) : Scalar Ω →L[ℝ] Scalar Ω :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (g.Φ t) (hm t)).toContinuousLinearMap

section
variable (g : Extension.Flow (closure Ω) ψ)
    (hm : ∀ t, MeasurePreserving (g.Φ t) (volume.restrict Ω) (volume.restrict Ω))
include hm

theorem action_ae (t : ℝ) (f : Scalar Ω) :
    ⇑(action g hm t f) =ᵐ[μ] (⇑f ∘ g.Φ t) := Lp.coeFn_compMeasurePreserving f (hm t)

theorem action_zero (f : Scalar Ω) : action g hm 0 f = f := by
  apply Lp.ext
  exact (action_ae g hm 0 f).trans (Eventually.of_forall fun x => by simp [g.identity])

theorem action_add (t s : ℝ) (f : Scalar Ω) :
    action g hm (t+s) f = action g hm t (action g hm s f) := by
  apply Lp.ext
  refine (action_ae g hm (t+s) f).trans (EventuallyEq.trans ?_
    (action_ae g hm t (action g hm s f)).symm)
  refine EventuallyEq.trans ?_ ((action_ae g hm s f).comp_tendsto
    (hm t).quasiMeasurePreserving.tendsto_ae).symm
  exact Eventually.of_forall fun x => by simp only [Function.comp_apply,add_comm t s,g.group]

theorem action_norm (t : ℝ) (f : Scalar Ω) : ‖action g hm t f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (g.Φ t) (hm t)).norm_map f

theorem slope_ae {f : Scalar Ω} {v : Plane → ℝ} (hv : Represents f v) (t : ℝ) :
    ⇑(slope (fun r => action g hm r f) 0 t) =ᵐ[μ]
      fun x => slope (fun r => v (g.Φ r x)) 0 t := by
  have h (r : ℝ) := (action_ae g hm r f).trans
    (hv.2.2.2.symm.comp_tendsto (hm r).quasiMeasurePreserving.tendsto_ae)
  simp only [slope_def_module,sub_zero]
  filter_upwards [Lp.coeFn_smul t⁻¹ (action g hm t f - action g hm 0 f),
    Lp.coeFn_sub (action g hm t f) (action g hm 0 f),h t,h 0] with x h₁ h₂ ht h0
  rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,ht,h0]
  rfl

omit hm in
theorem slope_bound {w : ℝ → ℝ} {a : ℝ → ℝ} (hw : ∀ t, HasDerivAt w (a t) t)
    {K : ℝ} (hK : ∀ t, ‖a t‖ ≤ K) (t : ℝ) : ‖slope w 0 t‖ ≤ ‖K‖ := by
  have he := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hw x).differentiableAt) (fun x _ => (hw x).deriv.symm ▸ hK x)
    (mem_univ 0) (mem_univ t)
  rw [slope_def_module,norm_smul,norm_inv]
  by_cases h : t = 0
  · simp [h]
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  rw [sub_zero,mul_comm K,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),one_mul]
  exact le_abs_self K

theorem action_deriv (dom : Domain Ω Γ) {f : Scalar Ω} {v : Plane → ℝ} (hv : Represents f v) :
    ∃ a : Scalar Ω, HasDerivAt (fun t => action g hm t f) a 0 ∧
      ⇑a =ᵐ[μ] fun x => fderiv ℝ v x (Extension.field ψ x) := by
  let A (x : Plane) := fderiv ℝ v x (g.Z x)
  have ha : Continuous A := (hv.1.continuous_fderiv (by simp)).clm_apply g.smooth.continuous
  have hc : HasCompactSupport A := by
    refine (hv.2.1.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx he
    exact hx (by simp [A,show fderiv ℝ v x = 0 from he])
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuous ha
  have hA : MemLp A 2 μ := ha.memLp_of_hasCompactSupport hc
  have hd (x : Plane) (t : ℝ) : HasDerivAt (fun r => v (g.Φ r x)) (A (g.Φ t x)) t :=
    (hv.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (g.curve x t)
  refine ⟨hA.toLp _,?_,?_⟩
  · let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
    rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_seq_tendsto]
    intro r hr
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_Lp_of_tendsto_ae_of_ae_norm_le (by norm_num) (by norm_num)
      (fun _ => Lp.aestronglyMeasurable _) (Lp.memLp _) (memLp_const K) ?_ ?_
    · intro n
      filter_upwards [slope_ae g hm hv (r n)] with x hx
      exact hx.symm ▸ slope_bound (hd x) (fun t => hK (g.Φ t x)) (r n)
    · filter_upwards [ae_all_iff.mpr (fun n => slope_ae g hm hv (r n)),hA.coeFn_toLp]
        with x hx he
      have h := (hasDerivAt_iff_tendsto_slope.mp (hd x 0)).comp hr
      rw [g.identity x] at h
      rw [he]
      exact h.congr (fun n => (hx n).symm)
  · filter_upwards [hA.coeFn_toLp,ae_restrict_mem dom.isOpen.measurableSet] with x hx he
    exact hx.trans (by unfold A; rw [g.agree x (subset_closure he)])

end

theorem pullback (dom : Domain Ω Γ) {ψ : Plane → ℝ} (g : Extension.Flow (closure Ω) ψ)
    (hm : ∀ t, MeasurePreserving (g.Φ t) μ μ) :
    ∃ P : ℝ → Scalar Ω →L[ℝ] Scalar Ω, (∀ f, P 0 f = f) ∧
      (∀ t s f, P (t+s) f = P t (P s f)) ∧ (∀ t f, ‖P t f‖ = ‖f‖) ∧
      Continuous (fun z : ℝ × Scalar Ω => P z.1 z.2) ∧
      (∀ t f, ⇑(P t f) =ᵐ[μ] (⇑f ∘ g.Φ t)) ∧
      (∀ f ∈ patchTests Ω Ω, ∀ v, Represents f v → ∃ a : Scalar Ω,
        HasDerivAt (fun t => P t f) a 0 ∧
        ⇑a =ᵐ[μ] fun x => fderiv ℝ v x (Extension.field ψ x)) := by
  refine ⟨action g hm,action_zero g hm,action_add g hm,action_norm g hm,?_,action_ae g hm,
    fun _ _ _ hv => action_deriv g hm dom hv⟩
  apply joint_of_tests dom _ (action_add g hm) (action_norm g hm)
  rintro f ⟨v,hv,_⟩
  obtain ⟨a,ha,_⟩ := action_deriv g hm dom hv
  exact ha.continuousAt

end Planar.Interior.Transport
