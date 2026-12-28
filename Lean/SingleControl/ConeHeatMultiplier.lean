module
public import SingleControl.ConeHeatOrder

/-! # The smooth drift as a multiplier at finite Sobolev orders -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {k : ℕ} {z : Scalar Ω} {G : H Ω}
  {M : Scalar Ω →L[ℝ] H Ω} {Y : Plane → Plane}

structure Field (M : Scalar Ω →L[ℝ] H Ω) (Y : Plane → Plane) : Prop where
  smooth : ContDiff ℝ ∞ Y
  multiplier : DriftMultiplier M
  acts : ∀ z, ⇑(M z) =ᵐ[volume.restrict Ω] fun x => z x • vector (Y x)

theorem Field.adjoint (a : Field M Y) (h : Domain Ω Γ) (G : H Ω) :
    ⇑(M.adjoint G) =ᵐ[volume.restrict Ω] fun x => ⟪vector (Y x),G x⟫_ℝ := by
  let f := fun x => ⟪vector (Y x),G x⟫_ℝ
  have hc : Continuous (fun x => vector (Y x)) := vectorEquiv.continuous.comp a.smooth.continuous
  obtain ⟨C,hC⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  have hf : MemLp f 2 (volume.restrict Ω) := by
    refine (Lp.memLp G).of_le_mul (c := C)
      (hc.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_restrict_mem h.isOpen.measurableSet] with x hx
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ (subset_closure hx)) (norm_nonneg _))
  have he : M.adjoint G = hf.toLp f := by
    apply ext_inner_left ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [a.acts v,hf.coeFn_toLp] with x h₁ h₂
    rw [h₁,h₂,real_inner_smul_left,Real.inner_apply,mul_comm]
  rw [he]
  exact hf.coeFn_toLp

theorem Field.order (a : Field M Y) (h : Domain Ω Γ) (hk : 0 < k)
    (hz : Order Ω (k+1) z) (hg : DirichletGraph z G) : Order Ω k (M.adjoint G) := by
  have h₁ := (hz.component h hg 0).mul h hk a.smooth.fst
  have h₂ := (hz.component h hg 1).mul h hk a.smooth.snd
  refine (h₁.add h₂).congr h ?_
  filter_upwards [a.adjoint h G] with x hx
  rw [hx]
  simp [PiLp.inner_apply,Fin.sum_univ_two,vector,mul_comm]

end SingleControl.Cone.Passive
