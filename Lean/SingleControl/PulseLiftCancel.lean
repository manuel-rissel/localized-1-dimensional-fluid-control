module

public import SingleControl.PulsePhysicalLoad
public import Boundary.ScalarCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Transport of the smooth background lift

The solenoidal field can have a nonzero normal component. The transported
test has compact support before passage to the Dirichlet graph closure.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {U z : Scalar Ω} {G D V : H Ω} {B : ℝ}

def DivergenceFree (V : H Ω) :=
  ∀ q : Plane → ℝ, ∀ h : ContDiff ℝ (⊤ : ℕ∞) q, ∀ k : HasCompactSupport q,
    tsupport q ⊆ Ω → ⟪gradTest Ω q h k,V⟫_ℝ = 0

structure SmoothLift (z : Scalar Ω) (D : H Ω) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  height : ∀ᵐ x ∂volume.restrict Ω, ‖z x‖ ≤ B
  slope : ∀ᵐ x ∂volume.restrict Ω, ‖D x‖ ≤ B
  smooth : ∃ ζ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧
    ⇑z =ᵐ[volume.restrict Ω] ζ ∧ ⇑D =ᵐ[volume.restrict Ω] Spatial.gradient ζ

namespace SmoothLift

theorem product (h : SmoothLift z D B) (V : H Ω) : Flux.Product z V := by
  refine ((Lp.memLp V).norm.const_mul B).mono'
    ((Lp.aestronglyMeasurable z).smul (Lp.aestronglyMeasurable V)) ?_
  filter_upwards [h.height] with x hx
  change ‖z x • V x‖ ≤ B*‖V x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem test (h : SmoothLift z D B) (hv : DivergenceFree V) (u : TestSpace Ω) :
    ⟪testGrad Ω u,Flux.term z V⟫_ℝ + ⟪Flux.term u.val D,V⟫_ℝ = 0 := by
  let q := representative Ω u
  have hr : Represents u.val q := representative_represents u
  obtain ⟨hq,kq,sq,eq⟩ := hr
  obtain ⟨ζ,hζ,hz,hd⟩ := h.smooth
  have he := hv (q*ζ) (hq.mul hζ) kq.mul_right (tsupport_mul_subset_left.trans sq)
  refine Eq.trans ?_ he
  change ⟪gradTest Ω q hq kq,Flux.term z V⟫_ℝ + _ = _
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_add
    (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  apply integral_congr_ae
  filter_upwards [gradTest_ae Ω (q*ζ) (hq.mul hζ) kq.mul_right,
    gradTest_ae Ω q hq kq, (h.product V).ae,
    (Flux.bounded u.val h.nonneg h.slope).1.ae,eq,hz,hd]
    with x h₀ h₁ h₂ h₃ h₄ h₅ h₆
  have hg : gradient (q*ζ) x = q x • gradient ζ x + ζ x • gradient q x := by
    change gradMap (fderiv ℝ (q*ζ) x) = _
    rw [fderiv_mul (hq.differentiable (by simp) _) (hζ.differentiable (by simp) _),
      map_add,map_smul,map_smul]
    rfl
  rw [h₀,h₁,h₂,h₃,← h₄,h₅,h₆,hg,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,add_comm]

theorem pairing (h : SmoothLift z D B) (hv : DivergenceFree V)
    (hg : DirichletGraph U G) :
    |⟪G,Flux.term z V⟫_ℝ| ≤ ‖U‖*(B*‖V‖) := by
  obtain ⟨q,hq,hd⟩ := hg
  apply le_of_tendsto_of_tendsto'
    ((hd.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Flux.term z V))).abs)
    (hq.norm.mul_const (B*‖V‖))
  intro n
  rw [eq_neg_of_add_eq_zero_left (h.test hv (q n)),abs_neg]
  have hn := norm_inner_le_norm (𝕜 := ℝ) (Flux.term (q n).val D) V
  rw [Real.norm_eq_abs] at hn
  exact hn.trans ((mul_le_mul_of_nonneg_right
    (Flux.bounded (q n).val h.nonneg h.slope).2 (norm_nonneg _)).trans_eq (by ring))

end SmoothLift
end SingleControl.Pulse.Cartesian.SlotEnergy
