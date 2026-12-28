module
public import SingleControl.TorusEvolutionAffine
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Joint continuity of the translated and dilated force -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b s c : ℝ}

variable {X : Type} {l : Filter X} {u v : X → ℝ} {f : Global E}

omit [NormedSpace ℝ E] in
theorem sample_continuous_data (a b : ℝ)
    (hu : Tendsto u l (𝓝 s)) (hv : Tendsto v l (𝓝 c))
    (hc : 0 < c) (hp : ∀ x, 0 < v x)
    {g : ℝ → E} (hg : Continuous g) (he : ⇑f =ᵐ[volume] g) :
    Tendsto (fun x => sample a b (u x) (v x) (hp x) f) l (𝓝 (sample a b s c hc f)) := by
  let w := fun p : ℝ × ℝ => fun t => ‖g (p.1+p.2*t) - g (s+c*t)‖ ^ 2
  have h : Continuous (fun p => ∫ t in Icc a b, w p t) :=
    continuous_parametric_integral_of_continuous (f := w) (by
      unfold Function.uncurry w
      fun_prop) isCompact_Icc
  have ht := (h.tendsto (s,c)).comp (hu.prodMk_nhds hv)
  have h0 : (∫ t in Icc a b,w (s,c) t) = 0 := by simp [w]
  rw [h0] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with x hx
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  rw [dist_sq]
  refine lt_of_eq_of_lt ?_ hx
  apply integral_congr_ae
  filter_upwards [sample_ae a b (u x) (hp x) f,sample_ae a b s hc f,
    ae_restrict_of_ae ((affine_qmp (u x) (hp x)).ae he),
    ae_restrict_of_ae ((affine_qmp s hc).ae he)] with t h₁ h₂ h₃ h₄
  change ‖_ - _‖ ^ 2 = ‖g (u x + v x*t) - g (s+c*t)‖ ^ 2
  rw [h₁,h₂,h₃,h₄]

theorem near_continuous (f : Global E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : Global E, dist f r ≤ δ ∧ ∃ g : ℝ → E, Continuous g ∧ ⇑r =ᵐ[volume] g := by
  obtain ⟨g,_,he,hg,hm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨hm.toLp g,?_,g,hg,hm.coeFn_toLp⟩
  rw [dist_eq_norm,Lp.norm_def]
  have hsub : ⇑(f - hm.toLp g) =ᵐ[volume] (⇑f - g) := by
    filter_upwards [Lp.coeFn_sub f (hm.toLp g),hm.coeFn_toLp] with t ht ht'
    rw [ht,Pi.sub_apply,ht']; rfl
  rw [eLpNorm_congr_ae hsub]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hδ.le)

theorem sample_tendsto (a b : ℝ)
    (hu : Tendsto u l (𝓝 s)) (hv : Tendsto v l (𝓝 c))
    (hc : 0 < c) (hp : ∀ x, 0 < v x)
    {F : X → Global E} (hf : Tendsto F l (𝓝 f)) :
    Tendsto (fun x => sample a b (u x) (v x) (hp x) (F x)) l (𝓝 (sample a b s c hc f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := Real.sqrt c⁻¹ + 1
  have hC : 0 < C := by unfold C; positivity
  have hlt : Real.sqrt c⁻¹ < C := lt_add_one _
  let δ := ε / 5 / C
  have hδ : 0 < δ := by unfold δ; positivity
  have he : C*δ = ε/5 := mul_div_cancel₀ _ hC.ne'
  obtain ⟨r,hr,g,hg,hg'⟩ := near_continuous f hδ
  have ht := sample_continuous_data a b hu hv hc hp hg hg'
  filter_upwards [(hv.inv₀ hc.ne').sqrt.eventually (gt_mem_nhds hlt),
    Metric.tendsto_nhds.mp hf δ hδ,Metric.tendsto_nhds.mp ht (ε/5) (by positivity)]
    with x h₁ h₂ h₃
  have h₄ := (sample_bound a b (u x) (hp x) (F x) r).trans
    (mul_le_mul (le_of_lt (show Real.sqrt (v x)⁻¹ < C from h₁))
      ((dist_triangle (F x) f r).trans (add_le_add h₂.le hr)) dist_nonneg hC.le)
  have h₅ := (sample_bound a b s hc r f).trans
    (mul_le_mul hlt.le ((dist_comm r f).le.trans hr) dist_nonneg hC.le)
  refine lt_of_le_of_lt (dist_triangle4 _ (sample a b (u x) (v x) (hp x) r)
    (sample a b s c hc r) _) ?_
  linarith only [h₃,h₄,h₅,he,hε]

end SingleControl.TorusEvolution
