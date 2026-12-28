module

public import Planar.Linearised.WallDerivative
public import Planar.Linearised.WallDerivativeProduct
public import Planar.WallEvolution.Rule

/-! # Differentiating a smooth carrier in transported coordinates

At the time of evaluation, the carrier is represented by its interior
test function. The velocity in the transport derivative is exactly the
reconstruction used in the packed coupling. Strong continuity suffices
to differentiate the remaining dependence on the carrier itself.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Operators

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev (Smooth ofSmooth scalar)
open Planar.Interior.Passage
open scoped ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
set_option maxHeartbeats 600000

include hv in
theorem carrier_fixed (b t : I) {Q Z : Data Ω} (hq : Q ∈ valid dom)
    (hz : Velocity dom Z (V t)) :
    HasDerivWithinAt (fun r => A.flow.transport.op b (A.flow.transport.clip r) Q.1)
      (A.flow.transport.op b t (Q.2.2.1 Z.1)) (Icc 0 S) t := by
  obtain ⟨q,rfl⟩ := hq
  let f : Smooth := ⟨representative Ω q, (representative_represents q).1⟩
  have he : scalar dom 0 (ofSmooth dom 0 f) = q.val :=
    Lp.ext ((Sobolev.scalar_ae dom 0 f).trans (representative_represents q).2.2.2)
  have ha : scalar dom 0 (A.advection hv 0 t (ofSmooth dom 1 f)) = coupling dom q Z.1 := by
    apply Lp.ext
    filter_upwards [A.advection_smooth hv 0 t f, coupling_ae dom q Z.1, hz] with x hx hc hy
    exact hx.trans ((congrArg (fderiv ℝ (representative Ω q) x) hy.symm).trans hc.symm)
  have hd := (scalar dom 0).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (A.forward_derivative hv 0 b t (ofSmooth dom 1 f))
  simp only [Function.comp_def, Sobolev.lower_smooth, A.spatial_scalar, he, ha] at hd
  exact hd

include hv in
theorem carrier_derivative {Y : Motion Ω}
    (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) (P : Motion Ω) (b t : I)
    (hp : P.q t ∈ valid dom) :
    HasDerivWithinAt (fun r => A.flow.transport.op b (A.flow.transport.clip r) (P.q r).1)
      (A.flow.transport.op b t (P.r t + (P.q t).2.2.1 (Y.q t).1)) (Icc 0 S) t := by
  let T := A.flow.transport
  let M : Perturbation S (Scalar Ω) := {
    op := T.op b
    strong := T.strong.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    bound := T.bound
    nonneg := T.nonneg
    estimate := T.estimate b }
  have hd := Perturbation.product_rule T.time M (P.deriv t).hasDerivWithinAt
    (A.carrier_fixed hv b t hp (hy t t.property))
  rw [projIcc_of_mem T.time t.property] at hd
  rw [map_add]
  exact hd

end Planar.Linearised.Wall.Operators
