module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceBochner
public import ControlFoundations.SobolevLimit

/-! # Sobolev differences and their space-time norms

Triangle estimates use the norm on the actual Sobolev space. In time we
require membership only almost everywhere and verify integrability for
the differences before comparing their integrals.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set MeasureTheory ControlFoundations ControlFoundations.Registry

attribute [local irreducible] TorusSobolev.HasOrder

variable {j : ℕ} {μ : Measure ℝ} {x y z : L2} {u v w : ℝ → L2}

/-- Square integrability in the physical Sobolev norm, for an arbitrary
time measure (in particular the restriction to a delayed interval). -/
def Square (j : ℕ) (μ : Measure ℝ) (u : ℝ → L2) : Prop :=
  AEStronglyMeasurable u μ ∧ (∀ᵐ t ∂μ, MemHs j (u t)) ∧
    Integrable (fun t => hsNorm j (u t) ^ 2) μ

theorem mem_sub (hx : MemHs j x) (hy : MemHs j y) : MemHs j (x-y) := by
  rw [SobolevNorm.memHs_iff_subspace] at hx hy ⊢
  exact Submodule.sub_mem _ hx hy

theorem hs_nonneg (j : ℕ) (x : L2) : 0 ≤ hsNorm j x :=
  mul_nonneg period_pos.le (Real.sqrt_nonneg _)

theorem hs_symm (hx : MemHs j x) (hy : MemHs j y) :
    hsNorm j (x-y) = hsNorm j (y-x) := by
  obtain ⟨a,rfl⟩ := (SobolevNorm.memHs_iff _ _).mp hx
  obtain ⟨b,rfl⟩ := (SobolevNorm.memHs_iff _ _).mp hy
  change hsNorm j (a-b).val = hsNorm j (b-a).val
  rw [ForceBochner.norm_eq, ForceBochner.norm_eq, norm_sub_rev]

theorem hs_triangle' (hx : MemHs j x) (hy : MemHs j y) (hz : MemHs j z) :
    hsNorm j (x-z) ≤ hsNorm j (x-y) + hsNorm j (y-z) := by
  obtain ⟨a,rfl⟩ := (SobolevNorm.memHs_iff _ _).mp hx
  obtain ⟨b,rfl⟩ := (SobolevNorm.memHs_iff _ _).mp hy
  obtain ⟨c,rfl⟩ := (SobolevNorm.memHs_iff _ _).mp hz
  change hsNorm j (a-c).val ≤ hsNorm j (a-b).val + hsNorm j (b-c).val
  rw [ForceBochner.norm_eq, ForceBochner.norm_eq, ForceBochner.norm_eq, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) period_pos.le

theorem hs_triangle (hx : MemHs j x) (hy : MemHs j y) (hz : MemHs j z) :
    hsNorm j (x-z) ≤ hsNorm j (y-x) + hsNorm j (y-z) := by
  rw [hs_symm hy hx]
  exact hs_triangle' hx hy hz

private theorem hs_sub_le (hx : MemHs j x) (hy : MemHs j y) :
    hsNorm j (x-y) ≤ hsNorm j x + hsNorm j y := by
  obtain ⟨a,rfl⟩ := (SobolevNorm.memHs_iff _ _).mp hx
  obtain ⟨b,rfl⟩ := (SobolevNorm.memHs_iff _ _).mp hy
  change hsNorm j (a-b).val ≤ _
  rw [ForceBochner.norm_eq, ForceBochner.norm_eq, ForceBochner.norm_eq, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) period_pos.le

theorem Square.sub (hu : Square j μ u) (hv : Square j μ v) :
    Square j μ (fun t => u t - v t) := by
  have hm : AEStronglyMeasurable (fun t => u t - v t) μ := hu.1.sub hv.1
  refine ⟨hm, ?_, ?_⟩
  · filter_upwards [hu.2.1,hv.2.1] with t ht hs
    exact mem_sub ht hs
  have hsm : AEMeasurable (fun t => ∑' k, hsTerm j (u t - v t) k) μ :=
    AEMeasurable.tsum (fun k =>
      ((SobolevLimit.continuous_term j k).comp_aestronglyMeasurable hm).aemeasurable)
  refine ((hu.2.2.add hv.2.2).const_mul 2).mono' ?_ ?_
  · exact ((aemeasurable_const.mul hsm.sqrt).pow_const 2).aestronglyMeasurable
  filter_upwards [hu.2.1,hv.2.1] with t ht hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (hs_nonneg _ _) (hs_sub_le ht hs) 2).trans add_sq_le

theorem integral_triangle' (hu : Square j μ u) (hv : Square j μ v) (hw : Square j μ w) :
    (∫ t, hsNorm j (u t - w t)^2 ∂μ) ≤ 2 *
      ((∫ t, hsNorm j (u t - v t)^2 ∂μ) + (∫ t, hsNorm j (v t - w t)^2 ∂μ)) := by
  have huv := (hu.sub hv).2.2
  have hvw := (hv.sub hw).2.2
  rw [← integral_add huv hvw, ← integral_const_mul]
  refine integral_mono_ae (hu.sub hw).2.2 ((huv.add hvw).const_mul 2) ?_
  filter_upwards [hu.2.1,hv.2.1,hw.2.1] with t ht hs hr
  exact (pow_le_pow_left₀ (hs_nonneg _ _) (hs_triangle' ht hs hr) 2).trans add_sq_le

theorem integral_triangle (hu : Square j μ u) (hv : Square j μ v) (hw : Square j μ w) :
    (∫ t, hsNorm j (u t - w t)^2 ∂μ) ≤ 2 *
      ((∫ t, hsNorm j (v t - u t)^2 ∂μ) + (∫ t, hsNorm j (v t - w t)^2 ∂μ)) := by
  have he : (∫ t, hsNorm j (v t - u t)^2 ∂μ) = ∫ t, hsNorm j (u t - v t)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu.2.1,hv.2.1] with t ht hs
    rw [hs_symm hs ht]
  rw [he]
  exact integral_triangle' hu hv hw

end Planar.Extras.TorusData
