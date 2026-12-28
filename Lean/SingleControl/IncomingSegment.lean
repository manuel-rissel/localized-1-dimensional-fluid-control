module
public import SingleControl.ForwardLimit
public import Boundary.ControlledScalar
public import Boundary.WallLinear
public import Boundary.DriftRemainder
public import Boundary.DriftPullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fast positive passages in the lifted wall equation -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {b ν σ δ r : ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) 1)

def signal (r σ b δ t : ℝ) := σ/δ * ψ ((t-(b-δ*1))/δ) * r

theorem signal_smooth (r σ b δ : ℝ) : ContDiff ℝ ∞ (signal r σ b δ) :=
  (contDiff_const.mul (smooth.comp ((contDiff_id.sub contDiff_const).div_const _))).mul contDiff_const

theorem signal_fast (r σ b : ℝ) (hδ : 0 < δ) (t : ℝ) :
    signal r σ b δ (fastTime b 1 δ t) = σ/δ * ψ t * r := by
  rw [signal,fastTime,add_sub_cancel_left,mul_div_cancel_left₀ _ hδ.ne']

theorem signal_start (r σ b : ℝ) (hδ : 0 < δ) : signal r σ b δ (b-δ*1) = 0 := by
  simpa [fastTime,outside (by simp : (0:ℝ) ∉ Ioo 0 1)] using signal_fast r σ b hδ 0

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω}

abbrev Forward (l : TraceLifts w) (ν r σ b δ : ℝ) (F : ℝ → H Ω) (x : X Ω) :=
  ScalarSegment l ν (b-δ*1) b F x 0 (signal r σ b δ)

def lifted (l : TraceLifts w) (r : ℝ) (y : Plane) := r * l.scalar.ζ y

def total (s : Forward l ν r σ b δ F x) (t : ℝ) :=
  s.z (fastTime b 1 δ t) + signal r σ b δ (fastTime b 1 δ t) • l.scalar.value

def injected (s : Forward l ν r σ b δ F x) (z : ℝ → Scalar Ω) :=
  (δ/σ) • (total s - z)

def Represents (s : Forward l ν r σ b δ F x) (D : Drift Ω) :=
  ∀ᵐ t ∂τ, ∀ f : Scalar Ω, ∀ᵐ y ∂μ,
    D t f y = f y • ((δ • (l.motion 0 (signal r σ b δ) s.z (fastTime b 1 δ t)).val 0 : H Ω) y)

theorem injected_zero (s : Forward l ν r σ b δ F x) (hδ : 0 < δ) (hi : z 0 = curl Ω x) :
    injected s z 0 = 0 := by
  simp only [injected,total,fastTime,Pi.smul_apply,Pi.sub_apply,mul_zero,add_zero,
    hi,s.initial,signal_start r σ b hδ,zero_smul,sub_self,smul_zero]

theorem injected_path (s : Forward l ν r σ b δ F x) (hg : s.graphBound)
    (hσ : 0 < σ) (hδ : 0 < δ) (hb : 0 ≤ b-δ*1)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) (hd : Represents s D)
    (hz : WeakDirichlet ν b 1 δ F D z G) :
    ∃ W, WallPath (δ*ν) 1 D (injected s z) W (incoming (lifted l r)) := by
  obtain ⟨W,p⟩ := s.remove_bulk hg continuous_zero (signal_smooth _ _ _ _).continuous
    zero_lt_one hδ hf hd hz hb
  have he : (fun t y => δ / σ * (signal r σ b δ (fastTime b 1 δ t) * l.scalar.ζ y)) =
      incoming (lifted l r) := by
    funext t y
    rw [signal_fast r σ b hδ,incoming,lifted]
    field_simp
  exact ⟨_,he ▸ p.smul (δ/σ)⟩

end SingleControl.Reversal
