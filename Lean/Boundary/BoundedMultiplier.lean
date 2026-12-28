module
public import Boundary.Balance
import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplication by an essentially bounded velocity

Hölder's inequality for the exponents ∞ and 2 gives a continuous
operator on scalar L² with values in vector L².
-/
@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

theorem bounded_multiplier {Ω : Set Plane} {u : H Ω}
    (hb : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ C) :
    ∃ M : Scalar Ω →L[ℝ] H Ω, ∀ z : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, M z x = z x • u x := by
  obtain ⟨C,hC⟩ := hb
  have hu : MemLp ⇑u ⊤ (volume.restrict Ω) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable u) C hC
  let B : Vec →L[ℝ] ℝ →L[ℝ] Vec := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  refine ⟨B.holderL (volume.restrict Ω) ⊤ 2 2 (hu.toLp u), fun z => ?_⟩
  filter_upwards [B.coeFn_holder (r := 2) (hu.toLp u) z, hu.coeFn_toLp] with x hx he
  exact hx.trans (by rw [he]; rfl)

end LocalizedBoundary
