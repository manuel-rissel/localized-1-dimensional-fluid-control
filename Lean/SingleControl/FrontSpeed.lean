module
public import SingleControl.FrontWidth
public import Boundary.VectorEquiv
public import Planar.WallData.Normal
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A positive speed agreeing with the true speed wherever the trace is large -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {u F : Plane → ℝ}

def Regularizes (Ω : Set Plane) (F u b : Plane → ℝ) (η : ℝ) : Prop :=
  ContDiff ℝ ∞ b ∧
  (∀ x, 0 < b x ∧ u x ≤ b x ∧ b x ≤ (u x)^2+1) ∧
  ∀ x ∈ frontier Ω, η ≤ |F x| → b x = u x

theorem regularize (hu : ContDiff ℝ ∞ u) (hF : Continuous F)
    (hon : ∀ x ∈ frontier Ω, F x ≠ 0 → 0 < u x)
    {η : ℝ} (hη : 0 < η) : ∃ b, Regularizes Ω F u b η := by
  let K := frontier Ω ∩ {x | η ≤ |F x|}
  have hk : IsClosed K := isClosed_frontier.inter (isClosed_le continuous_const hF.abs)
  have ho := isOpen_lt (continuous_const (y := 0)) hu.continuous
  have hs : K ⊆ {x | 0 < u x} := fun x hx =>
    hon _ hx.1 (abs_pos.mp (hη.trans_le hx.2))
  obtain ⟨χ,hχ,hr,hp,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hk hs
  let b := fun x => χ x * u x + (1 - χ x) * ((u x)^2 + 1)
  refine ⟨b,(hχ.mul hu).add ((contDiff_const.sub hχ).mul ((hu.pow 2).add contDiff_const)),
    fun x => ?_,fun x hx hx' => ?_⟩
  · have hm : u x ≤ (u x)^2 + 1 := by nlinarith [sq_nonneg (u x-1)]
    obtain ⟨hc,hc'⟩ := hr (mem_range_self x)
    have hl : u x ≤ b x := by
      unfold b
      linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hc')]
    refine ⟨?_,hl,?_⟩
    · by_cases h : 0 < u x
      · exact h.trans_le hl
      have hz : χ x = 0 := Function.notMem_support.mp (by rw [hp]; exact h)
      simp [b,hz]
      positivity
    · unfold b
      linarith only [mul_le_mul_of_nonneg_left hm hc]
  · simp [b,(he x).mp ⟨hx,hx'⟩]

variable {b : Plane → ℝ} {η : ℝ}

theorem Regularizes.error (h : Regularizes Ω F u b η) (hη : 0 < η)
    (hon : ∀ x ∈ frontier Ω, F x ≠ 0 → 0 < u x)
    {x : Plane} (hx : x ∈ frontier Ω) :
    let r := u x / b x
    |F x * r^2 - F x| ≤ η ∧ |F x * r^2 * (1-r)| ≤ η := by
  dsimp only
  by_cases hz : F x = 0
  · simp [hz,hη.le]
  have h₀ := hon x hx hz
  rcases le_or_gt η |F x| with he|he
  · rw [h.2.2 x hx he,div_self h₀.ne']
    simp [hη.le]
  have h₁ := (h.2.1 x).1
  have hr := div_pos h₀ h₁
  have ht := (div_le_one h₁).mpr (h.2.1 x).2.1
  have hs := pow_le_of_le_one hr.le ht (by decide : (2:ℕ) ≠ 0)
  have hh := hs.trans ht
  constructor
  · rw [← mul_sub_one,abs_mul,abs_of_nonpos (sub_nonpos.mpr hh)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [sq_nonneg (u x / b x)])).trans he.le
  · rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (u x / b x)),abs_of_nonneg (sub_nonneg.mpr ht)]
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ hr.le)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hh).trans he.le)

end SingleControl.Reversal
