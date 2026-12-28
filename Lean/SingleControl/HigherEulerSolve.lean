module
public import SingleControl.HigherEulerSource

/-! Both time directions for the forced linear equation with L¹ data. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Planar.Linearised Set Filter MeasureTheory
open scoped Interval Topology
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
variable {U : Kernel S E} {N : Perturbation S E} {g : ℝ → E} {x : E} {s t : Time S}

def Mild (U : Kernel S E) (N : Perturbation S E) (x : E) (g : ℝ → E) (s : I)
    (w : I → E) : Prop :=
  Continuous w ∧ ∀ t : I, w t = U.op t s x + (∫ r in (s:ℝ)..(t:ℝ), source U g t r) -
    ∫ r in (s:ℝ)..(t:ℝ), U.carry t (fun a => N.op a (w a)) r

def run (hu : U.Transport) (N : Perturbation S E) (x : E)
    (hg : IntegrableOn g (Icc 0 S)) : C(I × I,E) :=
  (U.correction N).solve (data hu x hg)

theorem mild (hu : U.Transport) (N : Perturbation S E) (x : E)
    (hg : IntegrableOn g (Icc 0 S)) (s : I) :
    Mild U N x g s (fun t => run hu N x hg (s,t)) := by
  refine ⟨(run hu N x hg).continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  intro t
  have he := DFunLike.congr_fun ((U.correction N).solve_eq (data hu x hg)) (s,t)
  change run hu N x hg (s,t) = data hu x hg (s,t) +
    (∫ r in (s:ℝ)..(t:ℝ), -U.carry t (fun a => N.op a (run hu N x hg (s,a))) r) at he
  rw [intervalIntegral.integral_neg,← sub_eq_add_neg] at he
  exact he

variable {w v : Time S → E}

theorem Mild.unique (h : Mild U N x g s w) (k : Mild U N x g s v) : w = v := by
  let a : C(I × I,E) := ⟨fun p => w p.2,h.1.comp continuous_snd⟩
  let b : C(I × I,E) := ⟨fun p => v p.2,k.1.comp continuous_snd⟩
  have he (t : I) : a (s,t) - b (s,t) = (U.correction N).step (a-b) (s,t) := by
    rw [map_sub,ContinuousMap.sub_apply]
    change w t - v t =
      (∫ r in (s:ℝ)..(t:ℝ), -U.carry t (fun j => N.op j (w j)) r) -
       ∫ r in (s:ℝ)..(t:ℝ), -U.carry t (fun j => N.op j (v j)) r
    rw [h.2 t,k.2 t,intervalIntegral.integral_neg,intervalIntegral.integral_neg]
    abel
  exact funext fun t => (U.correction N).unique_at a b s he t

omit [CompleteSpace E] in
theorem Mild.initial (h : Mild U N x g s w) (hu : U.Transport) : w s = x := by
  simpa only [hu.diag,intervalIntegral.integral_same,add_zero,sub_zero] using h.2 s

theorem Mild.transported (h : Mild U N x g s w) (hu : U.Transport)
    (hg : IntegrableOn g (Icc 0 S)) (b t : I) :
    U.op b t (w t) = U.op b s x + (∫ r in (s:ℝ)..(t:ℝ), source U g b r) -
      ∫ r in (s:ℝ)..(t:ℝ), U.carry b (fun a => N.op a (w a)) r := by
  have hc : Continuous (fun a => N.op a (w a)) := N.strong.comp (continuous_id.prodMk h.1)
  rw [h.2 t,map_sub,map_add,hu.comp,
    ← (U.op b t).intervalIntegral_comp_comm (between_int (source_int U hg t) s t),
    ← (U.op b t).intervalIntegral_comp_comm ((U.carry_continuous t hc).intervalIntegrable _ _)]
  simp only [Kernel.carry,source,hu.comp]

theorem data_bound (hu : U.Transport) (x : E) (hg : IntegrableOn g (Icc 0 S)) (s t : I) :
    ‖data hu x hg (s,t)‖ ≤ U.bound * (‖x‖ + ∫ r in Ι (s:ℝ) t, ‖g r‖) := by
  change ‖U.op t s x + ∫ r in (s:ℝ)..(t:ℝ), source U g t r‖ ≤ _
  rw [mul_add,← integral_const_mul]
  refine (norm_add_le _ _).trans (add_le_add (((U.op t s).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (U.estimate t s) (norm_nonneg _))) ?_)
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (integral_mono_ae
    ((intervalIntegrable_iff.mp (between_int (source_int U hg t) s t)).norm)
    ((intervalIntegrable_iff.mp (between_int hg s t)).norm.const_mul _)
    (Eventually.of_forall (source_bound U g t)))

theorem estimate (hu : U.Transport) (N : Perturbation S E) (x : E)
    (hg : IntegrableOn g (Icc 0 S)) (s t : I) :
    ‖run hu N x hg (s,t)‖ ≤ (Real.exp (U.bound*N.bound*S)*U.bound) *
      (‖x‖ + ∫ r in Ι (s:ℝ) t, ‖g r‖) := by
  rw [mul_assoc]
  refine ((U.correction N).solve_bound (data hu x hg) s t (B := U.bound *
    (‖x‖ + ∫ r in Ι (s:ℝ) t, ‖g r‖)) ?_).trans ?_
  · intro r hr
    have hsub : Ι (s:ℝ) r ⊆ Ι (s:ℝ) t := Ioc_subset_Ioc
      (le_min (min_le_left _ _) hr.1) (max_le (le_max_left _ _) hr.2)
    exact (data_bound hu x hg s r).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (integral_mono_measure (Measure.restrict_mono_set _ hsub)
        (.of_forall fun _ => norm_nonneg _)
        ((intervalIntegrable_iff.mp (between_int hg s t)).norm))) U.nonneg)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Kernel.length_le s t) (mul_nonneg U.nonneg N.nonneg)))
    (mul_nonneg U.nonneg (add_nonneg (norm_nonneg _) (integral_nonneg (fun _ => norm_nonneg _))))

end SingleControl.HigherEuler
