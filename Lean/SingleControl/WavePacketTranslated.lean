module
public import SingleControl.WavePacketOffset
public import SingleControl.WavePacketPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth translated targets at arbitrary depth -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word
open Set Filter
open scoped ContDiff Topology

def target (b : ℝ × ℝ → ℝ) (H : Ham) : VF :=
  translated (fun v z => b v • field H z)

variable {b : ℝ × ℝ → ℝ} {H : Ham} {R : ℝ}

theorem field_after_tail (hz : ∀ x D, R ≤ D → H x D = 0)
    {z : ℝ × ℝ} (hd : R < z.2) : field H z = 0 := by
  have hv : dd H z.1 z.2 = 0 := row_tail hz 1 z.1 z.2 hd
  simp [field,hv,dx_tail hz z.1 z.2 hd.le]

/-- In a full neighbourhood of q=0 the shifted depth is beyond the support,
even allowing the unshifted depth and the two frozen coordinates to vary. -/
theorem target_zero_near (b : ℝ × ℝ → ℝ) (hz : ∀ x D, R ≤ D → H x D = 0)
    {y : E} (hy : y.1.2 = 0) : target b H =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen {u : E | u.1.2^2 < Real.exp (u.2.2 - R)} :=
    isOpen_lt (continuous_fst.snd.pow 2) (continuous_snd.snd.sub continuous_const).rexp
  have hm : y ∈ {u : E | u.1.2^2 < Real.exp (u.2.2 - R)} := by
    simpa [hy] using Real.exp_pos (y.2.2 - R)
  filter_upwards [ho.mem_nhds hm] with u hu
  by_cases hq : u.1.2 = 0
  · simp [target,translated,hq]
  have he : Real.log (u.1.2^2) < u.2.2 - R :=
    (Real.log_lt_iff_lt_exp (sq_pos_of_ne_zero hq)).mpr hu
  have hd : R < (u.2 + offset u.1.2).2 := by
    simp only [offset,Prod.snd_add]
    linarith
  simp [target,translated,hq,field_after_tail hz hd]

theorem target_smooth (hb : ContDiff ℝ ∞ b) (h : Smooth H)
    (hz : ∀ x D, R ≤ D → H x D = 0) :
    ContDiff ℝ ∞ (target b H) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y.1.2 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (target_zero_near b hz hy)
  have hq : ContDiff ℝ ∞ (fun y : E => y.1.2) := contDiff_fst.snd
  have ho : ContDiffAt ℝ ∞ (fun u : E => offset u.1.2) y :=
    contDiffAt_const.prodMk ((hq.contDiffAt.pow 2).log (pow_ne_zero 2 hy)).neg
  have hd : ContDiffAt ℝ ∞ (fun u : E => u.2 + offset u.1.2) y :=
    contDiffAt_snd.add ho
  have hv : ContDiff ℝ ∞ (fun u : E => b u.1.1) := hb.comp contDiff_fst.fst
  have hs : ContDiffAt ℝ ∞
      (fun u : E => ((0 : Param), b u.1.1 • field H (u.2 + offset u.1.2))) y :=
    contDiffAt_const.prodMk (hv.contDiffAt.smul (h.field_smooth.contDiffAt.comp y hd))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hq.continuous.continuousAt.eventually_ne hy] with u hu
  simp only [target,translated,ite_eq_right hu]

/-- A bounded set in the translated coordinates requires only a finite
downward extension of the approximation domain. No lower bound on |q|
is needed. -/
theorem offset_lower (M : ℝ) (hm : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ y : E, ‖y‖ ≤ M → y.1.2 ≠ 0 → -L ≤ (y.2 + offset y.1.2).2 := by
  refine ⟨M + M^2,by positivity,fun y hy hq => ?_⟩
  have hp : |y.1.2| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans ((norm_fst_le _).trans hy)
  have hd : |y.2.2| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans ((norm_snd_le _).trans hy)
  have hlog := Real.log_le_sub_one_of_pos (sq_pos_of_ne_zero hq)
  have hs : y.1.2^2 ≤ M^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  simp only [offset,Prod.snd_add]
  linarith [(abs_le.mp hd).1]

end SingleControl.WavePacket.Word
