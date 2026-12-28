module
public import SingleControl.PeriodicBalanceSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Supporting slopes for the energy identity with frozen tests -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {A : ℝ → ℝ} {G : ℝ → V1 → ℝ} {z : ℝ → L2} {ε : ℝ}

def frozen (A : ℝ → ℝ) (G : ℝ → V1 → ℝ) (ε : ℝ) (v : V1) (s : ℝ) :=
  primitiveAt (fun r => A r ^ 2) s + ε * 2 * primitiveAt (fun r => G r v) s

theorem frozen_increment (ha : Integrable (fun t => A t ^ 2))
    (hg : ∀ v, Integrable (fun t => G t v)) (ε : ℝ) (v : V1) (s t : ℝ) :
    frozen A G ε v t - frozen A G ε v s =
      ∫ r in s..t, A r ^ 2 + ε * 2 * G r v := by
  unfold frozen primitiveAt
  rw [intervalIntegral.integral_add ha.intervalIntegrable ((hg v).const_mul _).intervalIntegrable,
    intervalIntegral.integral_const_mul,← intervalIntegral.integral_interval_sub_left
      (ha.intervalIntegrable (a := 0) (b := t)) (ha.intervalIntegrable (a := 0) (b := s)),
    ← intervalIntegral.integral_interval_sub_left
      ((hg v).intervalIntegrable (a := 0) (b := t)) ((hg v).intervalIntegrable (a := 0) (b := s))]
  ring

theorem frozen_lower (ha : Integrable (fun t => A t ^ 2))
    (hg : ∀ v, Integrable (fun t => G t v))
    (hb : ∀ t v, |G t v| ≤ A t * ‖v.val‖)
    (hε : ε = 1 ∨ ε = -1) (v : V1) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    -‖v.val‖^2 ≤ h⁻¹ * (frozen A G ε v (t+h) - frozen A G ε v t) := by
  let f := fun s => A s ^ 2 + ε * 2 * G s v
  have hf : Integrable f := ha.add ((hg v).const_mul _)
  have hfg : (fun _ => -‖v.val‖^2) ≤ f := by
    intro s
    dsimp only [f]
    have he := abs_le.mp (hb s v)
    rcases hε with rfl | rfl <;> nlinarith [sq_nonneg (A s - ‖v.val‖)]
  rw [frozen_increment ha hg, ← div_eq_inv_mul]
  change -‖v.val‖^2 ≤ (∫ s in t..t+h, f s) / h
  rcases lt_or_gt_of_ne hh with hh|hh
  · have hi := intervalIntegral.integral_mono (show t+h ≤ t by linarith)
      intervalIntegrable_const hf.intervalIntegrable hfg
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    rw [le_div_iff_of_neg hh,intervalIntegral.integral_symm]
    linarith
  · have hi := intervalIntegral.integral_mono (show t ≤ t+h by linarith)
      intervalIntegrable_const hf.intervalIntegrable hfg
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    rw [le_div_iff₀ hh]
    linarith

def frozenTest (z : ℝ → L2) (G : ℝ → V1 → ℝ) (t : ℝ) (v : V1) : Prop :=
  ∀ s : ℝ, pairing (z s) (z t) - pairing (z t) (z t) =
    primitiveAt (fun r => G r v) s - primitiveAt (fun r => G r v) t

private theorem inner_bound (u w : L2) :
    0 ≤ ‖u‖^2 - ‖w‖^2 - 2 * (pairing u w - pairing w w) := by
  have he := sq_nonneg ‖u-w‖
  have hw := norm_sub_sq (𝕜 := ℂ) u w
  have hd : pairing w w = ‖w‖ ^ 2 := PhysicalEnergy.complex_inner_self_re _
  rw [hd]
  change ‖u-w‖^2 = ‖u‖^2 - 2 * pairing u w + ‖w‖^2 at hw
  linarith only [he,hw]

theorem frozen_le (A : ℝ → ℝ) {t h : ℝ} {v : V1}
    (hp : frozenTest z G t v) (hh : 0 < ε*h) :
    h⁻¹ * (frozen A G ε v (t+h) - frozen A G ε v t) ≤
      h⁻¹ * ((primitiveAt (fun r => A r ^ 2) (t+h) + ε * ‖z (t+h)‖^2) -
        (primitiveAt (fun r => A r ^ 2) t + ε * ‖z t‖^2)) := by
  have hn : 0 ≤ h⁻¹ * ε := by
    rw [← div_eq_inv_mul,div_eq_mul_inv]
    rcases mul_pos_iff.mp hh with ⟨hε,hh⟩|⟨hε,hh⟩
    · exact (mul_pos hε (inv_pos.mpr hh)).le
    · exact (mul_pos_of_neg_of_neg hε (inv_lt_zero.mpr hh)).le
  have hx := inner_bound (z (t+h)) (z t)
  rw [hp (t+h)] at hx
  unfold frozen
  linarith only [mul_nonneg hn hx]

end SingleControl.PeriodicBalance
