module
public import SingleControl.PassageMove
public import SingleControl.ForwardMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Backward parametrization and vorticity bounds at the end of a positive passage -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff
variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ} (Y : Extension.Flow K u)
    (Z : Extension.Flow K' v) {σ R : ℝ}
local notation "μ" => volume.restrict Ω


def posPath (σ : ℝ) (x : Plane) (t : ℝ) :=
  plus Y Z σ t (Z.Φ (-(σ^3*gain)) (Y.Φ (-σ) x))

theorem posPath_end (σ : ℝ) (x : Plane) : posPath Y Z σ x 1 = x := by
  simp [posPath,plus,P_one,gain,← Z.group,Z.identity,← Y.group,Y.identity]

theorem posPath_source (σ : ℝ) (x : Plane) :
    posPath Y Z σ x 0 = Z.Φ (-(σ^3*gain)) (Y.Φ (-σ) x) := by
  simp [posPath,plus,P_zero,accrued_zero,Z.identity,Y.identity]

def Clear (Ω A I : Set Plane) (R d : ℝ) (a : Plane → ℝ → Plane) :=
  ∀ x ∈ Ω, x ∈ A → ∀ t ∈ Icc (0:ℝ) 1,
    a x t ∈ closedBall (0:Plane) R ∧ 2*d ≤ infDist (a x t) I

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
    {b ν δ r M : ℝ} {x : X Ω} {F : ℝ → H Ω} {z : ℝ → Scalar Ω}

theorem forward_end (s : Forward l ν r σ b δ F x) (hδ : 0 < δ) :
    total s 1 = s.z b := by
  have he := signal_fast r σ b hδ 1
  rw [outside (by simp : (1:ℝ) ∉ Ioo 0 1),mul_zero,zero_mul] at he
  rw [total,he,zero_smul,add_zero,fastTime,sub_add_cancel]

theorem forward_size (s : Forward l ν r σ b δ F x) (hσ : 0 < σ) (hδ : 0 < δ)
    (hm : ∀ᵐ y ∂μ, |injected s z 1 y| ≤ M) :
    ∀ᵐ y ∂μ, |(s.z b - z 1) y| ≤ σ/δ * M := by
  have he := total_eq s hσ hδ z 1
  rw [forward_end s hδ] at he
  rw [he,add_sub_cancel_right]
  filter_upwards [hm,Lp.coeFn_smul (σ/δ) (injected s z 1)] with y hy hy'
  rw [hy',Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (div_pos hσ hδ)]
  exact mul_le_mul_of_nonneg_left hy (div_pos hσ hδ).le

theorem forward_local {d ι : ℝ} {I : Set Plane} (s : Forward l ν r σ b δ F x) (hδ : 0 < δ)
    (hc : Clear Ω A I R d (posPath Y Z σ)) (hd : 0 < d)
    (hh : ∀ᵐ y ∂μ, d ≤ infDist y I → |total s 1 y-z 1 y| ≤ ι) :
    ∀ᵐ y ∂μ, y ∈ A → |(s.z b - z 1) y| ≤ ι := by
  filter_upwards [hh,ae_restrict_mem w.mean.dom.isOpen.measurableSet,Lp.coeFn_sub (s.z b) (z 1)]
    with y hy hyΩ he
  intro hyA
  have h := (hc y hyΩ hyA 1 (right_mem_Icc.mpr zero_le_one)).2
  rw [posPath_end] at h
  rw [he,Pi.sub_apply,← forward_end s hδ]
  exact hy (by linarith only [hd,h])

end SingleControl.Reversal
