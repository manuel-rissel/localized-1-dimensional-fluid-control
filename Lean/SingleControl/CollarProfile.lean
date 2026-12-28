module

public import SingleControl.CollarScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The approximate harmonic stream and its principal cancellation
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 600000

open WavePacket WavePacket.Word Real

/-- The decay rate is positive on the whole wall. Its squared value agrees
with the eikonal factor wherever the oscillating amplitude is nonzero. -/
structure Profile (L R : ℝ) where
  S : ℝ → ℝ
  Q : ℝ → ℝ
  V : ℝ → ℝ
  n : ℝ
  sine : Bool
  cut : Cut R
  smS : ContDiff ℝ ∞ S
  smQ : ContDiff ℝ ∞ Q
  smV : ContDiff ℝ ∞ V
  perS : Function.Periodic S L
  perQ : Function.Periodic Q L
  perV : Function.Periodic V L
  decay : ∀ s, 0 < V s
  cancel : ∀ s, V s ^ 2 * S s = n ^ 2 * deriv Q s ^ 2 * S s

variable {L R h : ℝ} {U : Set ℝ}

def Wall.packet (w : Wall L U) (z : Scale L) (χ : Cut R)
    (l : Leg U) (ha : w.Matches z (tsupport l.a.toFun)) : Profile L R where
  S s := l.time * w.φ s * l.a (w.q s)
  Q := w.q
  V s := |(l.n:ℝ)| * z.ρ s
  n := l.n
  sine := l.sine
  cut := χ
  smS := (contDiff_const.mul w.smooth_φ).mul (l.a.smooth.comp w.smooth_q)
  smQ := w.smooth_q
  smV := contDiff_const.mul z.smooth
  perS s := by simp only [w.repeat_φ s,w.repeat_q s]
  perQ := w.repeat_q
  perV s := by simp only [z.period s]
  decay s := mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr l.hn)) (z.pos s)
  cancel s := by
    by_cases h : w.q s ∈ tsupport l.a.toFun
    · rw [ha s h,mul_pow,sq_abs,sq_abs]
    simp [image_eq_zero_of_notMem_tsupport h]

namespace Profile
variable (p : Profile L R)

def X := trig p.n p.sine

theorem smX : ContDiff ℝ ∞ p.X := trig_smooth _ _

theorem second (x : ℝ) : deriv (deriv p.X) x = -p.n^2 * p.X x := trig_second _ _ _

def tail (h s d : ℝ) : ℝ := exp (-p.V s*d/h)

def F (h : ℝ) (x : Plane) : ℝ :=
  h^2 * p.S x.1 * p.cut.χ x.2 * p.tail h x.1 x.2 * p.X (p.Q x.1/h)

def physical (f : Frame L) (h : ℝ) := realize f R (p.F h)

theorem repeats (h : ℝ) : Repeats L (p.F h) := fun d s => by
  simp only [F,tail,p.perS s,p.perV s,p.perQ s]

theorem smooth (h : ℝ) : ContDiff ℝ ∞ (p.F h) := by
  have hS := p.smS
  have hQ := p.smQ
  have hV := p.smV
  have hχ := p.cut.smooth
  have hX := p.smX
  unfold F tail
  simp only [div_eq_mul_inv]
  fun_prop

theorem off (h s d : ℝ) (hd : R/2 ≤ |d|) : p.F h (s,d) = 0 := by
  simp [F,p.cut.off d hd]

theorem smooth_physical {Ω E : Set Plane} {δ : ℝ} {f : Frame L}
    (b : Band f Ω E δ R) (h : ℝ) : ContDiff ℝ ∞ (p.physical f h) :=
  b.smooth (p.repeats h) (p.smooth h) (p.off h)

theorem wall {Ω E : Set Plane} {δ : ℝ} {f : Frame L}
    (b : Band f Ω E δ R) (h s : ℝ) :
    p.physical f h (f.point s) = h^2 * p.S s * p.X (p.Q s/h) := by
  simpa [physical,Frame.chart,F,tail,p.cut.one 0 (by rw [abs_zero]; linarith [b.positive])] using
    b.realize_chart (p.repeats h) s (d := 0) (by simpa using b.positive)

end Profile
end SingleControl.CollarWave
