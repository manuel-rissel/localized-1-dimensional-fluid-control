module
public import Boundary.Background
import Boundary.WeakLaplacian

/-!
# Divergence from the normal trace

Interior tests eliminate the boundary term. The variational formula
for the trace of the derivative matrix then gives zero almost everywhere.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory

theorem trace_divergence {Ω Γ : Set Plane} {c : Chart Ω Γ} {a d : ℝ}
    (h : Domain Ω Γ) (u : H1 Ω) (hu : NormalTrace c a d (u.val 0)) :
    ∀ᵐ x ∂volume.restrict Ω, u.val 1 x 0 + u.val 2 x 1 = 0 := by
  have hz := Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  refine Filter.EventuallyEq.trans (f := fun x => u.val 1 x 0 + u.val 2 x 1)
    (laplacian_ae h.isOpen u 0 ?_) hz
  intro q hq hk hs
  rw [gradTest,inner_ofTest,hu.divergence_free q hq hk hs]
  have hi : (∫ x in Ω, q x * (0 : Scalar Ω) x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    rw [hx,Pi.zero_apply,mul_zero]
  rw [hi,neg_zero]

end LocalizedBoundary
