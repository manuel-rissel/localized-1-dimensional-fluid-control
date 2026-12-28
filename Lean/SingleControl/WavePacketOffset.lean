module
public import SingleControl.WavePacketWord
public import SingleControl.WavePacketLie
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Translation of the depth origin

For q nonzero the physical point is the translated point. The extra frozen
parameter is squared so that each translated elementary field extends
smoothly through zero, which represents infinite initial depth.
-/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word

def offset (q : ℝ) : ℝ × ℝ := (0,-Real.log (q^2))

def translated (F : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) : VF :=
  fun y => (0, if y.1.2 = 0 then 0 else F y.1.1 (y.2 + offset y.1.2))

end SingleControl.WavePacket.Word
