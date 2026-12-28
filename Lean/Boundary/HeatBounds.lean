module
public import Boundary.HeatMode
public import Boundary.ScalarTests

/-!
# Energy and dissipation of the Dirichlet heat modes

Each scalar estimate contains the reciprocal eigenvalue. This is exactly
the factor needed to normalize the corresponding gradient. Bessel's
inequality then controls the work of the prescribed vector field, with
the same bound for every finite set of modes.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω : Set Plane} {T κ : ℝ}

private theorem scaled_work (m : DirichletModes Ω) (i : m.ι) (F : ℝ → H Ω) :
    (κ * m.l i)⁻¹ * (∫ r in Icc (0:ℝ) T, (⟪m.G i,F r⟫_ℝ)^2) =
      κ⁻¹ * (∫ r in Icc (0:ℝ) T, (⟪(m.grad i).val,F r⟫_ℝ)^2) := by
  have h : √(m.l i) • (m.grad i).val = m.G i := by simpa using m.scaled_grad i 1
  rw [← h]
  simp_rw [real_inner_smul_left,mul_pow,Real.sq_sqrt (m.pos i).le]
  rw [integral_const_mul,mul_inv,mul_assoc,← mul_assoc (m.l i)⁻¹,
    inv_mul_cancel₀ (m.pos i).ne',one_mul]

private theorem heat_budget (m : DirichletModes Ω) (hk : 0 < κ) (x : Scalar Ω)
    (F : ℝ → H Ω) (hf : MemLp F 2 (volume.restrict (Icc 0 T))) (s : Finset m.ι) :
    (∑ i ∈ s, ((⟪m.e i,x⟫_ℝ)^2 + (κ * m.l i)⁻¹ * (∫ r in Icc (0:ℝ) T, (⟪m.G i,F r⟫_ℝ)^2))) ≤
      ‖x‖^2 + κ⁻¹ * (∫ r in Icc (0:ℝ) T, ‖F r‖^2) := by
  simp_rw [scaled_work]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk.le))
  · simpa [sq] using m.e.orthonormal.sum_inner_products_le (s := s) x
  · have hi (i : m.ι) : IntegrableOn (fun r => (⟪(m.grad i).val,F r⟫_ℝ)^2) (Icc 0 T) :=
      (hf.const_inner (𝕜 := ℝ) (m.grad i).val).integrable_sq
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_mono (integrable_finsetSum _ (fun i _ => hi i))
      (hf.integrable_norm_pow (by norm_num))
    intro r
    simpa [sq] using m.ambient_grad_orthonormal.sum_inner_products_le (s := s) (F r)

theorem heat_bounds (m : DirichletModes Ω) (hT : 0 < T) (hk : 0 < κ)
    (x : Scalar Ω) (F : ℝ → H Ω) (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    ∃ (c : m.ι → ℝ → ℝ) (B : ℝ), (∀ i, ContinuousOn (c i) (Icc 0 T)) ∧
      (∀ i t, t ∈ Icc 0 T → c i t = ⟪m.e i,x⟫_ℝ +
        ∫ r in (0:ℝ)..t, ⟪m.G i,F r⟫_ℝ - κ * m.l i * c i r) ∧
      (∀ (s : Finset m.ι) t, t ∈ Icc 0 T → (∑ i ∈ s, (c i t)^2) ≤ B) ∧
      ∀ s : Finset m.ι, (∫ r in Icc (0:ℝ) T, ∑ i ∈ s, m.l i * (c i r)^2) ≤ B := by
  choose c hc he hb using fun i : m.ι => heat_mode hT (mul_pos hk (m.pos i))
    ⟪m.e i,x⟫_ℝ (fun r => ⟪m.G i,F r⟫_ℝ) (hf.const_inner (𝕜 := ℝ) (m.G i))
  let B := ‖x‖^2 + κ⁻¹ * ∫ r in Icc (0:ℝ) T, ‖F r‖^2
  refine ⟨c,max B (B / κ),hc,he,?_,?_⟩
  · intro s t ht
    refine le_max_of_le_left (le_trans ?_ (heat_budget m hk x F hf s))
    apply Finset.sum_le_sum
    intro i _
    have hd : 0 ≤ κ * m.l i * ∫ r in Icc (0:ℝ) t, (c i r)^2 :=
      mul_nonneg (mul_pos hk (m.pos i)).le (integral_nonneg (fun _ => sq_nonneg _))
    refine ((le_add_of_nonneg_right hd).trans (hb i t ht)).trans (add_le_add le_rfl ?_)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (mul_pos hk (m.pos i)).le)
    exact integral_mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2))
      (Eventually.of_forall fun _ => sq_nonneg _)
      (hf.const_inner (𝕜 := ℝ) (m.G i)).integrable_sq
  · intro s
    apply le_max_of_le_right
    rw [le_div_iff₀ hk,mul_comm]
    have hi (i : m.ι) : IntegrableOn (fun r => m.l i * (c i r)^2) (Icc 0 T) :=
      (continuousOn_const.mul ((hc i).pow 2)).integrableOn_Icc
    rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
    refine le_trans ?_ (heat_budget m hk x F hf s)
    apply Finset.sum_le_sum
    intro i _
    rw [integral_const_mul,← mul_assoc]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hb i T ⟨hT.le,le_rfl⟩)

end LocalizedBoundary
