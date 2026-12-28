module
public import SingleControl.ResetEvolutionMotion

/-! # Free evolution after a short operation with positive duration -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {x y : H Ω} {T : ℝ}

theorem restart_cost (hs : s ∈ Icc 0 T) (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    cost (fun t => F (s+t)) 0 (T-s) ≤ cost F 0 T := by
  rw [cost_shift F s (sub_nonneg.mpr hs.2),add_zero,add_sub_cancel]
  exact cost_mono (Ioo_subset_Ioo_left hs.1) hf

theorem restart_force (hs : s ∈ Icc 0 T) (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => F (s+t)) 2 (volume.restrict (Icc 0 (T-s))) :=
  Planar.Interior.Passage.shift_force hs.1 hs.2 le_rfl hf

/-- An operation may consume part of a free interval. The same
reference velocity bounds the error at every later intermediate time. -/
theorem late_kinetic (dom : Domain Ω Γ) (hν : 0 < ν)
    (p : EnergyVelocity Ω ν T y G) (hg : MemLp G 2 (volume.restrict (Icc 0 T))) :
    ∃ C ≥ 0, ∀ {s t : ℝ} {F : ℝ → H Ω} {x : H Ω}, 0 ≤ s → s ≤ t → t ≤ T →
      MemLp F 2 (volume.restrict (Icc 0 T)) →
      ∀ u : EnergyVelocity Ω ν (T-s) x (fun r => F (s+r)),
      ‖u.U (t-s) - p.U t‖^2 ≤ C * penalty x (p.U s) F G T := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  let A (t : ℝ) := 1 + (4*K^2/ν)*‖p.w t‖^2
  refine ⟨Real.exp (∫ r in Ioc 0 T, A r),(Real.exp_pos _).le,?_⟩
  intro s t F x hs hst ht hf u
  have hst' : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  obtain ⟨v,hv,hw⟩ := p.restart dom hg hst'
  have hi : IntegrableOn A (Icc 0 T) :=
    (integrable_const 1).add ((p.energy.integrable_norm_pow (by norm_num)).const_mul _)
  have hA : (∫ r in (0:ℝ)..(t-s), A (s+r)) ≤ ∫ r in Ioc 0 T, A r := by
    rw [intervalIntegral.integral_comp_add_left A,add_zero,add_sub_cancel,
      intervalIntegral.integral_of_le hst]
    exact integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc hs ht))
      (Eventually.of_forall (fun _ => by unfold A; positivity)) (hi.mono_set Ioc_subset_Icc_self)
  have h := u.forced_stability v dom l hν (restart_force hst' hf) (restart_force hst' hg)
    (t-s) ⟨sub_nonneg.mpr hst,(sub_le_sub_iff_right s).mpr ht⟩
  have hc : 0 ≤ (∫ r in (0:ℝ)..(t-s), ‖curl Ω (u.w r - v.w r)‖^2) :=
    intervalIntegral.integral_nonneg (sub_nonneg.mpr hst) (fun _ _ => sq_nonneg _)
  have h' := (le_add_of_nonneg_right (mul_nonneg hν.le hc)).trans h
  simp only [Pi.sub_apply,hv,add_sub_cancel,hw] at h'
  have hh := restart_cost hst' (hf.sub hg)
  rw [cost_eq (sub_nonneg.mpr hst'.2)] at hh
  exact h'.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hA) (add_nonneg (sq_nonneg _) (cost_nonneg _ _ _))))

theorem restart_late (dom : Domain Ω Γ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (u : EnergyVelocity Ω ν (T-s) x (fun r => F (s+r))) :
    ∃ v : EnergyVelocity Ω ν (T-t) (u.U (t-s)) (fun r => F (t+r)), v.U (T-t) = u.U (T-s) := by
  obtain ⟨v,hv,_⟩ := u.restart dom (restart_force ⟨hs,hst.trans ht⟩ hf)
    (show t-s ∈ Icc 0 (T-s) from ⟨sub_nonneg.mpr hst,(sub_le_sub_iff_right s).mpr ht⟩)
  have he : v.U (T-s-(t-s)) = u.U (T-s) := by simp only [hv,add_sub_cancel]
  have hh : ∃ w : EnergyVelocity Ω ν (T-s-(t-s)) (u.U (t-s)) (fun r => F (s+(t-s+r))),
      w.U (T-s-(t-s)) = u.U (T-s) := ⟨v,he⟩
  rwa [show T-s-(t-s) = T-t by ring,
    show (fun r => F (s+(t-s+r))) = fun r => F (t+r) by simp only [← add_assoc,add_sub_cancel]] at hh

/-- Restart both trajectories at half time. Their durations thereafter
agree even when the perturbed free motion started late. -/
theorem late_strong (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (p : EnergyVelocity Ω ν T y G) (hg : MemLp G 2 (volume.restrict (Icc 0 T)))
    {w : X Ω} (hw : val Ω w = p.U T) :
    ∃ C ≥ 0, ∀ {s : ℝ} {F : ℝ → H Ω} {x : Solenoidal Ω} {q : Scalar Ω}, s ∈ Icc 0 (T/2) →
      MemLp F 2 (volume.restrict (Icc 0 T)) →
      Gap ν (T-s) (fun r => F (s+r)) x q →
      ‖q - curl Ω w‖^2 ≤ C * penalty x.val (p.U s) F G T := by
  have ht : T/2 ∈ Icc 0 T := ⟨(half_pos hT).le,(half_lt_self hT).le⟩
  obtain ⟨p',hp,_⟩ := p.restart dom hg ht
  have hw' : val Ω w = p'.U (T-T/2) := by simp only [hp,add_sub_cancel,hw]
  obtain ⟨C,hC,h⟩ := late_kinetic dom hν p hg
  obtain ⟨K,hK,hk⟩ := strong_endpoint p' dom hν (sub_pos.mpr (half_lt_self hT)) (restart_force ht hg)
  refine ⟨K*(C+1),by positivity,?_⟩
  intro s F x q hs hf hq
  obtain ⟨u,v,hv,rfl⟩ := hq
  obtain ⟨u',hu⟩ := restart_late dom hs.1 hs.2 ht.2 hf u
  refine (hk (restart_force ht hf) u' v w (hv.trans hu.symm) hw').trans ?_
  rw [mul_assoc,add_mul,one_mul]
  have he : cost (F-G) 0 T ≤ penalty x.val (p.U s) F G T :=
    le_add_of_nonneg_left (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (h hs.1 hs.2 ht.2 hf u) ((restart_cost ht (hf.sub hg)).trans he)) hK

end SingleControl.Reset
