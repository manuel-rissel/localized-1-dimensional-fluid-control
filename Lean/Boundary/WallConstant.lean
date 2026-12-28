module
public import Boundary.WallPath

/-!
# Constant comparison solutions

A constant has zero gradient. Its drift flux is a constant multiple of
the velocity and therefore pairs to zero with every interior gradient.
-/
@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω : Set Plane} [IsFiniteMeasure (volume.restrict Ω)]
local notation "μ" => volume.restrict Ω

private theorem drift_constant {D : Scalar Ω →L[ℝ] H Ω} (hd : DriftMultiplier D)
    (q : TestSpace Ω) (a : ℝ) :
    ⟪testGrad Ω q,D (Lp.const 2 μ a)⟫_ℝ = 0 := by
  obtain ⟨U,hU,hdiv⟩ := hd
  have he : D (Lp.const 2 μ a) = a • U := by
    apply Lp.ext
    filter_upwards [hU (Lp.const 2 μ a),Lp.coeFn_const 2 μ a,Lp.coeFn_smul a U]
      with y hy ha hs
    rw [hy,ha,hs]
    rfl
  have hr := representative_represents q
  have hz : ⟪testGrad Ω q,U⟫_ℝ = 0 := hdiv _ hr.1 hr.2.1 hr.2.2.1
  rw [he,real_inner_smul_right,hz,mul_zero]

theorem wall_constant (κ S : ℝ) (D : ℝ → Scalar Ω →L[ℝ] H Ω)
    (hm : MemLp D 2 (volume.restrict (Icc 0 S)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), DriftMultiplier (D t)) (a : ℝ) :
    WallPath κ S D (fun _ => Lp.const 2 μ a) (fun _ => 0) (fun _ _ => a) := by
  refine ⟨continuousOn_const,?_,memLp_const _,hd,hm,?_⟩
  · refine Eventually.of_forall fun t => ⟨contDiff_const,0,0,?_,?_,?_⟩
    · exact ⟨fun _ => 0,tendsto_const_nhds,by simp⟩
    · filter_upwards [Lp.coeFn_const 2 μ a,Lp.coeFn_zero ℝ 2 μ] with y hy hz
      rw [hy,hz,Pi.zero_apply,zero_add]
      rfl
    · exact Eventually.of_forall fun y => by simp [Spatial.gradient]
  intro q t ht
  have hi : IntervalIntegrable (fun s => D s (Lp.const 2 μ a)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set ((drift_memLp hm continuousOn_const).integrable (by norm_num))
        (Icc_subset_Icc_right ht.2))
  simp only [sub_self,inner_zero_right,smul_zero,sub_zero]
  refine Eq.symm (((innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi).symm.trans ?_)
  rw [intervalIntegral.integral_of_le ht.1]
  apply integral_eq_zero_of_ae
  have hs : Ioc 0 t ⊆ Icc 0 S := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hd] with s h using drift_constant h q a

end LocalizedBoundary
