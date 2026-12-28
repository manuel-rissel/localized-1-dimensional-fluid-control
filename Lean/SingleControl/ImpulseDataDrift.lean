module
public import SingleControl.ImpulseDataSpace

/-! # From strong convergence of drift coordinates to the velocity estimate -/
@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough
open scoped ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {T M R : ℝ}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {L : W →ₗ[ℝ] H Ω}
local notation "μ" => volume.restrict Ω


variable {q : ℕ → Lp W 2 (time T)} {z : Lp W 2 (time T)}

def flow (L : W →ₗ[ℝ] H Ω) (z : Lp W 2 (time T)) (t : ℝ) : H Ω := L (z t)

omit [FiniteDimensional ℝ W] in
theorem Bound.dist (h : Bound L M) (v w : W) :
    ∀ᵐ x ∂μ, ‖L v x - L w x‖ ≤ M * ‖v-w‖ := by
  have hd := h (v-w)
  rw [map_sub] at hd
  filter_upwards [hd,Lp.coeFn_sub (L v) (L w)] with x hx he
  rwa [he,Pi.sub_apply] at hx

omit [FiniteDimensional ℝ W] in
theorem Bound.distance (h : Bound L M) (hq : Tendsto q atTop (𝓝 z)) :
    ∃ d : ℕ → Lp ℝ 2 (time T), Tendsto d atTop (𝓝 0) ∧
      ∀ n, VelocityDistance (flow L (q n)) (flow L z) (d n) := by
  let d (n : ℕ) := M • (Lp.memLp (q n - z)).norm.toLp _
  refine ⟨d,?_,?_⟩
  · have hh (n : ℕ) : ‖d n‖ = ‖M‖ * ‖q n - z‖ := by
      unfold d
      rw [norm_smul]
      congr 1
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [Lp.norm_sq_eq_integral_norm_sq,Lp.norm_sq_eq_integral_norm_sq]
      exact integral_congr_ae (((Lp.memLp (q n - z)).norm.coeFn_toLp).mono fun t ht =>
        by simp only [ht,norm_norm])
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,hh]
    simpa using ((hq.sub_const z).norm.const_mul ‖M‖)
  intro n
  filter_upwards [Lp.coeFn_smul M ((Lp.memLp (q n - z)).norm.toLp _),
    (Lp.memLp (q n - z)).norm.coeFn_toLp,Lp.coeFn_sub (q n) z] with t ht hy he
  unfold d
  rw [ht,Pi.smul_apply,hy,he,Pi.sub_apply,smul_eq_mul]
  exact h.dist _ _

theorem Bound.velocity (h : Bound L M) (hm : 0 ≤ M) (hu : ∀ᵐ t ∂time T, ‖z t‖ ≤ R) :
    Velocity T (M * R) (flow L z) := by
  refine ⟨L.continuous_of_finiteDimensional.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable z),?_⟩
  exact hu.mono fun t ht => (h (z t)).mono fun _ hy => hy.trans
    (mul_le_mul_of_nonneg_left ht hm)

omit [FiniteDimensional ℝ W] [NormedSpace ℝ W] in
theorem limit_bound (hq : Tendsto q atTop (𝓝 z)) (hu : ∀ n, ∀ᵐ t ∂time T, ‖q n t‖ ≤ R) :
    ∀ᵐ t ∂time T, ‖z t‖ ≤ R := by
  obtain ⟨ρ,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp hq).exists_seq_tendsto_ae
  filter_upwards [he,ae_all_iff.mpr hu] with t ht hs
  exact le_of_tendsto ht.norm (Eventually.of_forall fun n => hs (ρ n))

end SingleControl.ImpulseData

