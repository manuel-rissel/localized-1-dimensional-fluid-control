module
public import SingleControl.TimeMass
import Mathlib.Tactic.Linarith

/-! # Joint smooth-control data down to zero margin -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.JointWall
open scoped Topology ContDiff
variable {d a w σ : ℝ} {f : ℝ → ℝ}

variable {P : Type} [TopologicalSpace P] {r : P → Margin d}

def regularSignal (A : P → ℝ → ℝ) : Prop :=
  (∀ p, ContDiff ℝ ∞ (A p)) ∧
  Continuous (fun i : P × ℝ => A i.1 i.2) ∧
  Continuous (fun i : P × ℝ => deriv (A i.1) i.2)

theorem regular_zero (P : Type) [TopologicalSpace P] :
    regularSignal (fun _ : P => (0 : ℝ → ℝ)) := by
  exact ⟨fun _ => contDiff_const,continuous_const,by simp; exact continuous_const⟩

theorem Density.regular (h : Density f) (hd : 0 < d) (hr : Continuous r) (a w : ℝ) :
    regularSignal (fun k => JointWall.delay a (padded f w d (r k))) := by
  let R (i : P × ℝ) := (r i.1).val
  let B (i : P × ℝ) := span d (r i.1)
  let U (i : P × ℝ) := (i.2 - a - R i) / B i
  have cr : Continuous R := (hr.comp continuous_fst).subtype_val
  have cb : Continuous B := continuous_const.sub (continuous_const.mul cr)
  have hb (i) : B i ≠ 0 := (span_pos hd _).ne'
  have cu : Continuous U := ((continuous_snd.sub continuous_const).sub cr).div cb hb
  have cw : Continuous (fun i => w / B i) := continuous_const.div cb hb
  refine ⟨fun k => (h.smooth_pad w _).comp (contDiff_id.sub contDiff_const),
    cw.mul (h.smooth.continuous.comp cu),?_⟩
  have he (i : P × ℝ) : deriv (JointWall.delay a (padded f w d (r i.1))) i.2 =
      w / B i * (deriv f (U i) * (1/B i)) := by
    have hu := (((hasDerivAt_id' i.2).sub_const a).sub_const (R i)).div_const (B i)
    have hf := (h.smooth.differentiable (by simp) (U i)).hasDerivAt
    exact ((hf.comp i.2 hu).const_mul (w / B i)).deriv
  simp_rw [he]
  exact cw.mul (((h.smooth.continuous_deriv (by simp)).comp cu).mul
    (continuous_const.div cb hb))

theorem regularSignal.scale {A : P → ℝ → ℝ} (h : regularSignal A) :
    regularSignal (fun k => Wall.scale (A k)) := by
  refine ⟨fun k => contDiff_const.mul (h.1 k),continuous_const.mul h.2.1,?_⟩
  have he (i : P × ℝ) : deriv (Wall.scale (A i.1)) i.2 = 2/3 * deriv (A i.1) i.2 :=
    (((h.1 i.1).differentiable (by simp) i.2).hasDerivAt.const_mul (2/3:ℝ)).deriv
  simp_rw [he]
  exact continuous_const.mul h.2.2

end SingleControl.Reversal
