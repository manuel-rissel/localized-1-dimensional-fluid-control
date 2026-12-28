module
public import Boundary.Spatial
public import PDE.Analysis.MeasureTheory.DominatedLp

/-!
# Strong convergence under bounded scalar multiplication

For the derivative of a scalar truncation both the scalar coefficient
and the gradient vary. First keep the gradient fixed and apply dominated
convergence. The remaining error is bounded in L² by the uniform bound
on the coefficient times the L² distance of the gradients.
-/
@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology

variable {Ω : Set Plane} {W : H Ω}
local notation "μ" => volume.restrict Ω

theorem bounded_smul_exists {a : Plane → ℝ} {C : ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) :
    ∃ V : H Ω, ∀ᵐ x ∂μ, V x = a x • W x := by
  have h : MemLp (fun x => a x • W x) 2 μ := by
    refine (Lp.memLp W).of_le_mul (c := C) (ha.smul (Lp.aestronglyMeasurable W)) ?_
    filter_upwards [hb] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact ⟨h.toLp _,h.coeFn_toLp⟩

theorem bounded_smul_limit {U : ℕ → H Ω} {a : Plane → ℝ} {b : ℕ → Plane → ℝ}
    {V : H Ω} {Y : ℕ → H Ω} {C : ℝ}
    (hu : Tendsto U atTop (𝓝 W))
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖b n x‖ ≤ C)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun n => b n x) atTop (𝓝 (a x)))
    (hv : ∀ᵐ x ∂μ, V x = a x • W x)
    (hy : ∀ n, ∀ᵐ x ∂μ, Y n x = b n x • U n x)
    (hmeas : ∀ n, AEStronglyMeasurable (b n) μ) :
    Tendsto Y atTop (𝓝 V) := by
  choose Z hz using fun n => bounded_smul_exists (W := W) (hmeas n) (hb n)
  have hZ : Tendsto Z atTop (𝓝 V) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_Lp_of_tendsto_ae_of_ae_norm_le (by norm_num) (by norm_num)
      (fun n => Lp.aestronglyMeasurable (Z n)) (Lp.memLp V) ((Lp.memLp W).const_smul C) ?_ ?_
    · intro n
      filter_upwards [hz n,hb n] with x hx hc
      rw [hx,Pi.smul_apply,norm_smul,norm_smul]
      exact mul_le_mul_of_nonneg_right (hc.trans (le_abs_self C)) (norm_nonneg _)
    · filter_upwards [ae_all_iff.mpr hz,ha,hv] with x hx ht he
      simp only [hx,he]
      exact ht.smul tendsto_const_nhds
  apply hZ.congr_dist
  have ht : Tendsto (fun n => C * ‖U n - W‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) ?_
  intro n
  change dist (Z n) (Y n) ≤ C * ‖U n - W‖
  rw [dist_comm,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (Y n) (Z n),Lp.coeFn_sub (U n) W,hy n,hz n,hb n]
    with x h₁ h₂ h₃ h₄ hc
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end LocalizedBoundary
