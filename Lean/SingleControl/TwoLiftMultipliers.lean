module
public import SingleControl.TwoLiftFeedback
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Continuous flux multipliers from spatially smooth lifts -/
@[expose] public noncomputable section
namespace SingleControl.TwoLift
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {h : Domain Ω Γ}
  {T : ℝ} {Y : H Ω} {x : Scalar Ω} {F G P J D : ℝ → H Ω}
  {α a b : ℝ → ℝ} {W Z : ℝ → Scalar Ω} {z₀ z₁ : Scalar Ω} {D₀ D₁ : H Ω}
  {ζ₀ ζ₁ : Plane → ℝ} {g : Signals c T}
local notation "μ" => volume.restrict Ω


abbrev Operator (Ω : Set Plane) := Scalar Ω →L[ℝ] H Ω

/-- Multiplication by a fixed bounded velocity. -/
def Right (M : Operator Ω) (V : H Ω) : Prop :=
  ∀ z : Scalar Ω, ∀ᵐ y ∂μ, M z y = z y • V y

/-- Multiplication of inverse curl by a fixed bounded scalar. -/
def Left (h : Domain Ω Γ) (N : Operator Ω) (z : Scalar Ω) : Prop :=
  ∀ q : Scalar Ω, ∀ᵐ y ∂μ, N q y = z y • recover h q y

variable {M N : Operator Ω} {U V : H Ω}

theorem Right.add (hm : Right M U) (hn : Right N V) : Right (M+N) (U+V) := by
  intro z
  filter_upwards [hm z,hn z,Lp.coeFn_add U V,Lp.coeFn_add (M z) (N z)] with y h₁ h₂ h₃ h₄
  rw [add_apply,h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂,smul_add]

theorem Right.smul (hm : Right M U) (r : ℝ) : Right (r • M) (r • U) := by
  intro z
  filter_upwards [hm z,Lp.coeFn_smul r U,Lp.coeFn_smul r (M z)] with y h₁ h₂ h₃
  rw [smul_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₁,smul_comm]

theorem Left.add (hm : Left h M z₀) (hn : Left h N z₁) : Left h (M+N) (z₀+z₁) := by
  intro z
  filter_upwards [hm z,hn z,Lp.coeFn_add z₀ z₁,Lp.coeFn_add (M z) (N z)] with y h₁ h₂ h₃ h₄
  rw [add_apply,h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂,add_smul]

theorem Left.smul (hm : Left h M z₀) (r : ℝ) : Left h (r • M) (r • z₀) := by
  intro z
  filter_upwards [hm z,Lp.coeFn_smul r z₀,Lp.coeFn_smul r (M z)] with y h₁ h₂ h₃
  rw [smul_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₁,smul_eq_mul,mul_smul]

theorem multipliers (h : Domain Ω Γ) (hζ : ContDiff ℝ ∞ ζ₀) :
    ∃ M N : Operator Ω, Right M (recover h (read h hζ.continuous)) ∧
      Left h N (read h hζ.continuous) := by
  let z := read h hζ.continuous
  have hz : ⇑z =ᵐ[μ] ζ₀ := read_ae h hζ.continuous
  obtain ⟨V,hV,hv⟩ := h.smooth_reconstruction hζ hz
  obtain ⟨C,hC⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn
    hV.continuous.continuousOn
  have hb : ∀ᵐ y ∂μ, ‖recover h z y‖ ≤ C := by
    filter_upwards [hv,ae_restrict_mem h.isOpen.measurableSet] with y hy hi
    exact (congrArg norm hy).trans_le (hC y (subset_closure hi))
  obtain ⟨M,hm⟩ := bounded_multiplier ⟨C,hb⟩
  obtain ⟨B,hB⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn
    hζ.continuous.continuousOn
  have hu : MemLp ⇑z ⊤ μ := by
    apply memLp_top_of_bound (Lp.aestronglyMeasurable z) B
    filter_upwards [hz,ae_restrict_mem h.isOpen.measurableSet] with y hy hi
    exact (congrArg norm hy).trans_le (hB y (subset_closure hi))
  let S : ℝ →L[ℝ] Vec →L[ℝ] Vec := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨M,(S.holderL μ ⊤ 2 2 (hu.toLp z)).comp (recover h),hm,fun q => ?_⟩
  filter_upwards [S.coeFn_holder (r := 2) (hu.toLp z) (recover h q),hu.coeFn_toLp] with y hy he
  exact hy.trans (by rw [he]; rfl)

end SingleControl.TwoLift
