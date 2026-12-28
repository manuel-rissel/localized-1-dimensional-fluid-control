module
public import SingleControl.MotionUniqueGradient
public import Boundary.VelocityLady

/-!
# Interpolation before imposing a normal boundary condition

The original velocities need not be tangent. Apply the scalar inequality
in the boundary atlas to both components of a general H¹ jet.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall.Kinetic
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane}


variable {E : Type} [NormedAddCommGroup E]

structure Fourth (Ω : Set Plane) (f : Plane → E) (C : ℝ) : Prop where
  mem : MemLp f 4 (volume.restrict Ω)
  bound : (eLpNorm f 4 (volume.restrict Ω)).toReal^2 ≤ C

theorem fourth_of_integral {f : Plane → E} {C : ℝ} (hc : 0 ≤ C)
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hi : IntegrableOn (fun x => ‖f x‖^4) Ω) (he : (∫ x in Ω, ‖f x‖^4) ≤ C^2) :
    Fourth Ω f C := by
  constructor
  · apply (integrable_norm_rpow_iff hf (by norm_num) (by norm_num)).mp
    simpa [IntegrableOn] using hi
  · rw [FlowAnalysis.CompactLadyzhenskaya.integral_norm_pow_eq _ hf 4 (by norm_num)] at he
    apply (sq_le_sq₀ (sq_nonneg _) hc).mp
    rw [← pow_mul]
    simpa using he

theorem Fourth.integral {f : Plane → E} {C : ℝ} (h : Fourth Ω f C) :
    IntegrableOn (fun x => ‖f x‖^4) Ω ∧ (∫ x in Ω, ‖f x‖^4) ≤ C^2 := by
  refine ⟨h.mem.integrable_norm_pow (by norm_num),?_⟩
  rw [FlowAnalysis.CompactLadyzhenskaya.integral_norm_pow_eq _ h.mem.aestronglyMeasurable 4
    (by norm_num)]
  have H := pow_le_pow_left₀ (sq_nonneg _) h.bound 2
  rw [← pow_mul] at H
  simpa using H

theorem Fourth.mono {f : Plane → E} {C D : ℝ} (h : Fourth Ω f C) (hCD : C ≤ D) :
    Fourth Ω f D := ⟨h.mem,h.bound.trans hCD⟩

structure ScalarLady (Ω : Set Plane) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  estimate : ∀ w : Scalar Ω, ∀ G : H Ω, Interior w G →
    Fourth Ω (⇑w) (C * ‖w‖ * (‖w‖ + ‖G‖))

theorem scalar_lady (dom : Domain Ω Γ) : ∃ C, ScalarLady Ω C := by
  obtain ⟨C,hC,hl⟩ := atlas_lady (region_open dom.isOpen) (region_bounded dom.bounded)
    dom.graphBoundary
  refine ⟨C,hC,?_⟩
  intro w G hw
  obtain ⟨hi,hq⟩ := hl _ _ ((Lp.memLp w).comp_measurePreserving (inverse_volume dom.isOpen))
    (velocity_memLp dom.isOpen G) (hw.weak dom.isOpen)
  have hi' := ((coord_volume dom.isOpen).integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← coord_integral dom.isOpen] at hq
  simp only [Function.comp_def,vectorEquiv.symm_apply_apply] at hi' hq
  apply fourth_of_integral (by positivity) (Lp.aestronglyMeasurable _) hi'
  rw [Lp.norm_def,Lp.norm_def]
  rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable w) (inverse_volume dom.isOpen),
    ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable G) (inverse_volume dom.isOpen)]
  exact hq

private def rowGradient (u : H1 Ω) (j : Fin 2) : H Ω :=
  vectorField (fun i => component Ω j (u.val i.succ))

private theorem rowGradient_ae (u : H1 Ω) (j i : Fin 2) :
    ∀ᵐ x ∂volume.restrict Ω, rowGradient u j x i = u.val i.succ x j := by
  filter_upwards [vectorField_ae (fun l => component Ω j (u.val l.succ)),
    component_ae Ω j (u.val i.succ)] with x hx he
  exact (hx i).trans he

private theorem rowGradient_bound (u : H1 Ω) (j : Fin 2) : ‖rowGradient u j‖ ≤ ‖u‖ := by
  have hj (w : H Ω) : Integrable (fun x => ‖w x‖^2) (volume.restrict Ω) :=
    (Lp.memLp w).integrable_norm_pow (by norm_num)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp
  rw [Lp.norm_sq_eq_integral_norm_sq]
  refine (integral_mono_ae (hj _) ((hj (u.val 1)).add (hj (u.val 2))) ?_).trans ?_
  · filter_upwards [rowGradient_ae u j 0,rowGradient_ae u j 1] with x h₀ h₁
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,h₀,h₁]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u.val 1 x) j) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u.val 2 x) j) 2)
  · simp only [Pi.add_apply]
    rw [integral_add (hj (u.val 1)) (hj (u.val 2)),← Lp.norm_sq_eq_integral_norm_sq,
      ← Lp.norm_sq_eq_integral_norm_sq]
    change _ ≤ ‖u.val‖^2
    rw [norm_jet_sq]
    exact add_le_add (le_add_of_nonneg_left (sq_nonneg _)) le_rfl

private theorem rowGradient_weak (u : H1 Ω) (j : Fin 2) :
    Interior (component Ω j (u.val 0)) (rowGradient u j) := by
  intro i q hq hk hs
  let e : Plane → Vec := fun _ => unit j
  have he (x : Plane) : fderiv ℝ (q • e) x (axis i) =
      fderiv ℝ q x (axis i) • unit j :=
    congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
      ((hq.differentiable (by simp) x).hasFDerivAt.smul_const (unit j)).fderiv
  have h := (mem_H1_iff Ω u.val).mp u.property (q • e) (hq.smul contDiff_const)
    hk.smul_right ((tsupport_smul_subset_left q e).trans hs) i
  rw [← add_eq_zero_iff_eq_neg,add_comm,add_eq_zero_iff_eq_neg] at h
  refine Eq.trans (integral_congr_ae ?_) (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [component_ae Ω j (u.val 0)] with x hx
    simp [he,hx,unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm]
  · filter_upwards [rowGradient_ae u j i] with x hx
    simp [e,unit,hx,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm]

private theorem component_norm (u : H Ω) (j : Fin 2) : ‖component Ω j u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
  rw [eLpNorm_congr_ae (component_ae Ω j u)]
  exact eLpNorm_mono ((Lp.memLp u).eval_piLp j).aestronglyMeasurable
    (fun _ => PiLp.norm_apply_le _ _)

variable {C : ℝ}

private theorem row_bound (l : ScalarLady Ω C) (u : H1 Ω) (j : Fin 2) :
    Fourth Ω (fun x => u.val 0 x j) (2*C * ‖u.val 0‖ * ‖u‖) := by
  have hh := l.estimate _ _ (rowGradient_weak u j)
  have hC := l.nonneg
  have hu := component_norm (u.val 0) j
  have hsum : ‖component Ω j (u.val 0)‖ + ‖rowGradient u j‖ ≤ 2 * ‖u‖ := by
    rw [two_mul]
    exact add_le_add (hu.trans (PiLp.norm_apply_le u.val 0)) (rowGradient_bound u j)
  refine ⟨hh.mem.ae_eq (component_ae Ω j _),?_⟩
  rw [← eLpNorm_congr_ae (component_ae Ω j _)]
  exact hh.bound.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hu hC) hsum
    (by positivity) (by positivity)).trans_eq (by ring))

private theorem vector_four (v : Vec) : ‖v‖ ^ 4 ≤ 2 * (‖v 0‖ ^ 4 + ‖v 1‖ ^ 4) := by
  rw [show (4 : ℕ) = 2*2 by rfl,pow_mul,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  rw [← sub_nonneg,show 2 * (‖v 0‖ ^ (2*2) + ‖v 1‖ ^ (2*2)) -
    (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ^ 2 = (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2)^2 by ring]
  exact sq_nonneg _

theorem ScalarLady.velocity (l : ScalarLady Ω C) (u : H1 Ω) :
    Fourth Ω (⇑(u.val 0)) (4*C * ‖u.val 0‖ * ‖u‖) := by
  obtain ⟨hi,h₀⟩ := (row_bound l u 0).integral
  obtain ⟨hj,h₁⟩ := (row_bound l u 1).integral
  have ht := (Integrable.add hi hj).const_mul 2
  have hu : IntegrableOn (fun x => ‖u.val 0 x‖ ^ 4) Ω := by
    refine ht.mono' ((Lp.aestronglyMeasurable (u.val 0)).norm.pow 4) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact vector_four _
  have hC := l.nonneg
  refine fourth_of_integral (by positivity) (Lp.aestronglyMeasurable _) hu ?_
  refine (integral_mono hu ht (fun x => vector_four _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end SingleControl.Wall.Kinetic
