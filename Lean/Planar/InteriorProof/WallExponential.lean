module

public import Planar.Interior
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Separation by real exponentials

Exponentials of linear forms multiply by addition of the forms. Their
algebra therefore acts on the compactly supported functions annihilated
by all exponential tests. Stone-Weierstrass on the support makes the
square integral of every such function vanish.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

private def Killed (F : Plane → ℝ) :=
  ∀ L : Plane →L[ℝ] ℝ, (∫ x, Real.exp (L x) * F x) = 0

private theorem integrable_test {F : Plane → ℝ} (hf : Continuous F)
    (hc : HasCompactSupport F) (g : C(Plane, ℝ)) (L : Plane →L[ℝ] ℝ) :
    Integrable (fun x => Real.exp (L x) * (g x * F x)) :=
  (L.continuous.rexp.mul (g.continuous.mul hf)).integrable_of_hasCompactSupport
    hc.mul_left.mul_left

private def multipliers : Subalgebra ℝ C(Plane, ℝ) where
  carrier := {g | ∀ F : Plane → ℝ, Continuous F → HasCompactSupport F →
    Killed F → Killed (fun x => g x * F x)}
  mul_mem' := by
    intro f g hf hg F hF hc h
    simp only [ContinuousMap.mul_apply,mul_assoc]
    exact hf _ (g.continuous.mul hF) hc.mul_left (hg _ hF hc h)
  add_mem' := by
    intro f g hf hg F hF hc h L
    simp only [ContinuousMap.add_apply,add_mul,mul_add]
    rw [integral_add (integrable_test hF hc f L) (integrable_test hF hc g L),
      hf F hF hc h L,hg F hF hc h L,add_zero]
  algebraMap_mem' := by
    intro r F hF hc h L
    change (∫ x, Real.exp (L x) * (r * F x)) = 0
    simp_rw [mul_left_comm _ r,integral_const_mul,h L,mul_zero]

private def expTest (L : Plane →L[ℝ] ℝ) : C(Plane, ℝ) :=
  ⟨fun x => Real.exp (L x), L.continuous.rexp⟩

private theorem expTest_mem (L : Plane →L[ℝ] ℝ) : expTest L ∈ multipliers := by
  intro F hF hc h M
  change (∫ x, Real.exp (M x) * (Real.exp (L x) * F x)) = 0
  simp_rw [← mul_assoc,← Real.exp_add]
  exact h (M + L)

private theorem separates : multipliers.SeparatesPoints := by
  intro x y hxy
  obtain ⟨L,hL⟩ : ∃ L : Plane →L[ℝ] ℝ, L x ≠ L y := by
    by_cases h : x.1 = y.1
    · exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,fun he => hxy (Prod.ext h he)⟩
    exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,h⟩
  exact ⟨_,⟨expTest L,expTest_mem L,rfl⟩,fun he => hL (Real.exp_injective he)⟩

theorem exp_unique {F : Plane → ℝ} (hf : Continuous F) (hc : HasCompactSupport F)
    (h : ∀ L : Plane →L[ℝ] ℝ, (∫ x, Real.exp (L x) * F x) = 0) : F = 0 := by
  have hi : Integrable (fun x => F x * F x) :=
    (hf.mul hf).integrable_of_hasCompactSupport hc.mul_left
  have hn (x : Plane) : 0 ≤ F x * F x := mul_self_nonneg _
  have hz : (∫ x, F x * F x) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    have ht : Tendsto (fun ε : ℝ => ε * ∫ x, ‖F x‖) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ => ε * ∫ x, ‖F x‖) := continuous_id.mul continuous_const
      simpa only [zero_mul] using (hcont.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨g,hg,hclose⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        separates ⟨F,hf⟩ hc (show 0 < ε from hε)
    have he : (∫ x, g x * F x) = 0 := by
      simpa using hg F hf hc h 0
    have ig : Integrable (fun x => g x * F x) :=
      (g.continuous.mul hf).integrable_of_hasCompactSupport hc.mul_left
    rw [← sub_zero (∫ x, F x * F x),← he,← integral_sub hi ig,← integral_const_mul]
    apply integral_mono (hi.sub ig) ((hf.integrable_of_hasCompactSupport hc).norm.const_mul ε)
    intro x
    change F x * F x - g x * F x ≤ ε * ‖F x‖
    by_cases hx : x ∈ tsupport F
    · rw [← sub_mul]
      apply (le_abs_self _).trans
      rw [abs_mul,abs_sub_comm]
      have hδ : |g x - F x| < ε := hclose x hx
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hδ.le (abs_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have he := (integral_eq_zero_iff_of_nonneg hn hi).mp hz
  apply Measure.eq_of_ae_eq (μ := volume) _ hf continuous_const
  filter_upwards [he] with x hx
  exact mul_self_eq_zero.mp hx

end Planar.Interior.Shifts
