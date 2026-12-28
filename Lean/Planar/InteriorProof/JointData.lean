module

public import Planar.InteriorProof.SmoothLp

/-! # Joint smoothness controls all four components of the test data -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Plane → E}

theorem smooth_slice (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_dx (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => fderiv ℝ (f t))) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun z : ℝ × Plane => f z.1)) :=
    hf.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

theorem smooth_lap {g : ℝ → Plane → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => planarLap (g t))) := by
  have h := smooth_dx (smooth_dx hg)
  exact ((h.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((h.clm_apply contDiff_const).clm_apply contDiff_const)

theorem smooth_spatial_grad {g : ℝ → Plane → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => Spatial.gradient (g t))) :=
  gradMap.contDiff.comp (smooth_dx hg)

def dt (f : ℝ → Plane → E) (t : ℝ) (x : Plane) :=
  fderiv ℝ (Function.uncurry f) (t,x) (1,0)

theorem smooth_dt (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (dt f)) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dt_deriv (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) (x : Plane) :
    HasDerivAt (fun u => f u x) (dt f t x) t := by
  have h := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h

variable {g : ℝ → Plane → ℝ} {q : ℝ → TestSpace Ω}

theorem coupling_continuous (dom : Domain Ω Γ)
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hq : ∀ t, representative Ω (q t) = g t) :
    Continuous (fun t => coupling dom (q t)) := by
  let F (t : ℝ) (x : Plane) := (fderiv ℝ (g t) x).comp vectorEquiv.symm.toContinuousLinearMap
  have hc : Continuous (Function.uncurry F) :=
    (smooth_dx hg).continuous.clm_comp continuous_const
  let P := (val Ω).comp (reconstruction dom.curl_bijective).toContinuousLinearMap
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(‖P‖+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [uniform_near dom hc t hd] with u hu
  rw [dist_eq_norm]
  have he : δ * ‖P‖ < ε := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_right (lt_add_one _) hd).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_) he
  intro z
  have hb : ‖coupling dom (q u) z - coupling dom (q t) z‖ ≤ δ * ‖P z‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,
      Lp.coeFn_sub (coupling dom (q u) z) (coupling dom (q t) z),
      coupling_ae dom (q u) z,coupling_ae dom (q t) z] with x hx he hu' ht'
    rw [he,Pi.sub_apply,hu',ht',hq,hq]
    exact ((F u x - F t x).le_opNorm (P z x)).trans
      (mul_le_mul_of_nonneg_right (hu x (subset_closure hx)) (norm_nonneg _))
  rw [sub_apply,mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left (P.le_opNorm _) hd.le)

theorem pack_continuous (dom : Domain Ω Γ)
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hq : ∀ t, representative Ω (q t) = g t) :
    Continuous (fun t => pack dom (q t)) := by
  have hv : Continuous (fun t => (q t).val) := L2_continuous dom hg.continuous (fun t => by
    rw [← hq]; exact (representative_represents (q t)).2.2.2.symm)
  have hg' : Continuous (fun t => testGrad Ω (q t)) :=
    L2_continuous dom (smooth_spatial_grad hg).continuous (fun t => by
      rw [← hq]; exact grad_ae (q t))
  have hl : Continuous (fun t => lap (q t)) :=
    L2_continuous dom (smooth_lap hg).continuous (fun t => by
      rw [← hq]; exact lap_ae (q t))
  exact hv.prodMk (hg'.prodMk ((coupling_continuous dom hg hq).prodMk hl))

end Planar.Interior.Passage
