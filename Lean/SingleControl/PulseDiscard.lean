module

public import SingleControl.PulseSurvivors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A zero-trace estimate in a thin boundary strip

Integrate the squared normal derivative along each inward segment.
Positivity of the Jacobian out to twice the collar width supplies
a uniform lower bound on the shorter segment.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Motion
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {L δ h M : ℝ} {A E : Set Plane} {q : Plane → ℝ} {f : Frame L}

section
variable (T : Tube f A E δ)
include T

lemma narrow_volume (hh : h ≤ δ) (g : Plane → ℝ) (hg : IntegrableOn g A) :
    (∫ x in f.map '' strip L h, g x) =
      ∫ s in Ico (0:ℝ) L, ∫ d in Ioo (0:ℝ) h, f.J s d * g (f.chart s d) := by
  have hs : MeasurableSet (strip L h) := measurableSet_Ico.prod measurableSet_Ioo
  have hi' : InjOn f.map (strip L h) := by
    apply T.injective.mono
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans_le hh⟩
  have hsub : f.map '' strip L h ⊆ A := by
    refine Subset.trans ?_ (interior_subset (s := A))
    rw [T.part]
    rintro _ ⟨p,hp,rfl⟩
    exact Or.inl ⟨p,⟨hp.1,hp.2.1,hp.2.2.trans_le hh⟩,rfl⟩
  let F := fun x => |(fderiv ℝ f.map x).det| • g (f.map x)
  have hi : IntegrableOn F (strip L h) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
      (fun x _ => (f.diff x).hasFDerivAt.hasFDerivWithinAt) hi' g).mp (hg.mono_set hsub)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x _ => (f.diff x).hasFDerivAt.hasFDerivWithinAt) hi']
  change (∫ x in Ico (0:ℝ) L ×ˢ Ioo (0:ℝ) h, F x) = _
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [setIntegral_prod F hi]
  refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun d hd => ?_
  have hj := T.regular s d ⟨hd.1.le,by linarith [hd.1,hd.2]⟩
  have he : (fderiv ℝ f.map (s,d)).det = f.J s d := f.jacobian s d
  simp only [F,he,abs_of_pos hj,smul_eq_mul]
  rfl

lemma jac_lower {d : ℝ} (hd : d ∈ Icc 0 δ) (s : ℝ) : 1/2 ≤ f.J s d := by
  have he := T.regular s (2*d) ⟨by linarith [hd.1],by linarith [hd.2]⟩
  unfold Frame.J at he ⊢
  linarith

private lemma line_sq (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hs : tsupport q ⊆ interior A)
    {d : ℝ} (hd : 0 < d) (s : ℝ) :
    q (f.chart s d)^2 ≤ 4*d * ∫ r in Ioo (0:ℝ) d, ‖Spatial.gradient q (f.chart s r)‖^2 := by
  have hw : f.point s ∈ frontier A := by rw [T.wall]; exact mem_range_self _
  have hz : q (f.point s) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hw.2 (hs h))
  have hh := segment_bound q hq (f.point s) (d • f.n s)
  rw [hz,sub_zero] at hh
  let g := fun t => ‖Spatial.gradient q (f.chart s t)‖^2
  have he : (∫ t in Ioc (0:ℝ) 1, ‖Spatial.gradient q (f.point s - t • d • f.n s)‖^2) =
      d⁻¹ * ∫ r in Ioo (0:ℝ) d, g r := by
    simp_rw [smul_smul]
    change (∫ t in Ioc (0:ℝ) 1, g (t*d)) = _
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_right g hd.ne',zero_mul,one_mul,
      intervalIntegral.integral_of_le hd.le,integral_Ioc_eq_integral_Ioo,smul_eq_mul]
  rw [he] at hh
  have hn : ‖d • f.n s‖ ≤ d := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le (f.unit_norm s)
  have hp : 0 ≤ ∫ r in Ioo (0:ℝ) d, g r := integral_nonneg (fun _ => sq_nonneg _)
  refine hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by norm_num)) (by positivity)).trans_eq ?_)
  rw [← mul_assoc]
  congr 1
  field_simp

private lemma strip_line (hh : h ∈ Ioc 0 δ) (hM : 0 ≤ M) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hs : tsupport q ⊆ interior A) (s : ℝ) (hb : ∀ d ∈ Ioo 0 h, f.J s d ≤ M) :
    (∫ d in Ioo (0:ℝ) h, f.J s d * q (f.chart s d)^2) ≤
      8*M*h^2 * ∫ d in Ioo (0:ℝ) h, f.J s d * ‖Spatial.gradient q (f.chart s d)‖^2 := by
  let g := fun d => ‖Spatial.gradient q (f.chart s d)‖^2
  let R := ∫ d in Ioo (0:ℝ) h, f.J s d * g d
  have hg : Continuous g := by
    have hc := continuous_gradient hq
    unfold g Frame.chart
    fun_prop
  have hj : Continuous (f.J s) := by unfold Frame.J; fun_prop
  have hpos (d : ℝ) (hd : d ∈ Ioo 0 h) := jac_lower T
    (show d ∈ Icc 0 δ from ⟨hd.1.le,hd.2.le.trans hh.2⟩) s
  have hR : (∫ r in Ioo (0:ℝ) h, g r) ≤ 2*R := by
    unfold R
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (((hj.mul hg).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul 2)
      measurableSet_Ioo ?_
    intro r hr
    change g r ≤ 2*(f.J s r*g r)
    nlinarith [mul_le_mul_of_nonneg_right (hpos _ hr) (show 0 ≤ g r from sq_nonneg _)]
  have hr : 0 ≤ R := by
    have he : 0 ≤ ∫ r in Ioo (0:ℝ) h, g r := integral_nonneg (fun _ => sq_nonneg _)
    linarith
  have h₀ := hh.1
  have hu (d : ℝ) (hd : d ∈ Ioo 0 h) : ‖f.J s d * q (f.chart s d)^2‖ ≤ M*(4*h*(2*R)) := by
    have hsub : Ioo 0 d ⊆ Ioo 0 h := Ioo_subset_Ioo_right hd.2.le
    have hi := setIntegral_mono_set (μ := volume) (hg.integrableOn_Icc.mono_set
      (Ioo_subset_Icc_self (a := 0) (b := h)))
      (Eventually.of_forall (fun _ => (sq_nonneg _ : 0 ≤ g _)))
      (Eventually.of_forall (fun _ => @hsub _))
    have he : 0 ≤ f.J s d := by linarith [hpos d hd]
    rw [Real.norm_of_nonneg (mul_nonneg he (sq_nonneg _))]
    refine mul_le_mul (hb d hd) ((line_sq T hq hs hd.1 s).trans ?_) (sq_nonneg _) hM
    exact mul_le_mul (by linarith [hd.2]) (hi.trans hR)
      (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (μ := volume) (by simp : volume (Ioo (0:ℝ) h) < ⊤) hu).trans_eq ?_
  rw [volume_real_Ioo,sub_zero,max_eq_left hh.1.le]
  change M*(4*h*(2*R))*h = 8*M*h^2*R
  ring


omit T in
private lemma line_integrable {g : Plane → ℝ} (hg : Continuous g) :
    IntegrableOn (fun s => ∫ d in Ioo (0:ℝ) h, f.J s d * g (f.chart s d)) (Ico 0 L) := by
  let H := fun (s d : ℝ) => f.J s d * g (f.chart s d)
  have hc : Continuous (Function.uncurry H) := by
    unfold Function.uncurry H Frame.J Frame.chart
    fun_prop
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict (Ico (0:ℝ) L)).prod (volume.restrict (Ioo (0:ℝ) h))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
  exact hi.integral_prod_left

theorem strip_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 δ, ∀ q : Plane → ℝ,
    ∀ hq : ContDiff ℝ (⊤ : ℕ∞) q, ∀ k : HasCompactSupport q, tsupport q ⊆ interior A →
    (∫ x in f.map '' strip L h, q x ^ 2) ≤ C*h^2*‖gradTest (interior A) q hq k‖^2 := by
  have hc : Continuous (Function.uncurry f.J) := by unfold Function.uncurry Frame.J; fun_prop
  obtain ⟨M,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 L ×ˢ Icc 0 δ) hc.continuousOn
  have hM := (norm_nonneg _).trans (hm (0,0) ⟨⟨le_rfl,f.length.le⟩,le_rfl,T.depth.le⟩)
  refine ⟨8*M,by positivity,fun h hh q hq k hs => ?_⟩
  have hg : Continuous (fun x => ‖Spatial.gradient q x‖^2) := (continuous_gradient hq).norm.pow 2
  have hv : Continuous (fun x => q x ^ 2) := hq.continuous.pow 2
  have hi : Integrable (fun x => ‖Spatial.gradient q x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (continuous_gradient hq).aestronglyMeasurable).mp
      ((continuous_gradient hq).memLp_of_hasCompactSupport (compact_gradient k))
  have he := setIntegral_le_integral (s := f.map '' strip L h) hi
    (Eventually.of_forall fun _ => sq_nonneg _)
  rw [grad_integral (interior A) q hq k hs] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8*M*h^2))
  rw [narrow_volume T hh.2 _ (hv.continuousOn.integrableOn_compact T.compact),
    narrow_volume T hh.2 _ hi.integrableOn,← integral_const_mul]
  refine setIntegral_mono_on (line_integrable hv)
    ((line_integrable hg).const_mul _) measurableSet_Ico ?_
  intro s hs'
  refine strip_line T hh hM hq hs s ?_
  intro d hd
  have hb := hm (s,d) ⟨Ico_subset_Icc_self hs',hd.1.le,hd.2.le.trans hh.2⟩
  exact (le_abs_self _).trans (by simpa [Function.uncurry] using hb)

end
end SingleControl.Pulse.Cartesian.Motion
