module
public import SingleControl.WavePacketCalculus
public import SingleControl.WavePacketTrigPrimitive

/-! # Finite Fourier targets with smooth depth coefficients -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket

open scoped ContDiff

inductive Fourier : Ham → Prop
  | basic {g f : ℝ → ℝ} (hg : Trig g) (hf : ContDiff ℝ ∞ f)
      (hz : ∃ R : ℝ, ∀ D ≥ R, f D = 0) : Fourier (tensor g f)
  | add {H G} : Fourier H → Fourier G → Fourier (H+G)

theorem Fourier.smooth {H : Ham} (h : Fourier H) : Smooth H := by
  induction h with
  | basic hg hf _ => exact smooth_tensor hg.smooth hf
  | add _ _ a b => exact a.add b

theorem Fourier.periodic {H : Ham} (h : Fourier H) : Function.Periodic H (2 * Real.pi) := by
  induction h with
  | basic hg _ _ => intro x; funext D; simp only [tensor, hg.periodic x]
  | add _ _ a b => exact a.add b

end SingleControl.WavePacket
