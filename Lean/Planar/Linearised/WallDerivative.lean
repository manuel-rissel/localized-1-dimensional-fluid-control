module

public import Planar.Linearised.WallDerivativeDensity
public import Planar.Linearised.WallDerivativeField
public import Planar.Linearised.WallDerivativeLift

/-! # The Eulerian derivative in a bounded fluid domain

The actual motion differentiates the pullback on smooth restrictions.
The spatial Hᵐ⁺¹ to Hᵐ bound then extends the derivative to arbitrary
Sobolev data. The conclusion for a mild solution uses only the higher
regularity of its value at the time of differentiation.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Operators

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev (State Smooth ofSmooth lower scalar)
open scoped ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 900000

private theorem pull_derivative (m : ℕ) (b : I) (v : Smooth) :
    ∃ f : ℝ → State dom m, ∀ t : I,
      f t = (A.spatial m).op b t
        (lower dom m (m+1) (Nat.le_succ m) (ofSmooth dom (m+1) v)) ∧
      HasDerivAt f ((A.spatial m).op b t (A.advection hv m t (ofSmooth dom (m+1) v))) t := by
  let F := fun r => A.pull b r v
  have hf : ContDiff ℝ ∞ (fun p : ℝ × Plane => (F p.1).val p.2) :=
    (Sobolev.smooth v).comp (A.smooth.comp
      ((contDiff_fst.prodMk (contDiff_const (c := (b:ℝ)))).prodMk contDiff_snd))
  obtain ⟨g,_,hg,hd⟩ := Sobolev.smooth_tangent dom m F hf
  refine ⟨fun r => ofSmooth dom m (F r), fun t => ⟨?_,?_⟩⟩
  · rw [Sobolev.lower_smooth,A.spatial_smooth]
  · have he : ofSmooth dom m (g t) =
        (A.spatial m).op b t (A.advection hv m t (ofSmooth dom (m+1) v)) := by
      apply Sobolev.scalar_injective dom m
      rw [A.spatial_scalar]
      apply Lp.ext
      refine (Sobolev.scalar_ae dom m (g t)).trans
        (Filter.EventuallyEq.trans ?_ (A.flow.formula b t _).symm)
      filter_upwards [(A.flow.area t b).quasiMeasurePreserving.ae (A.advection_smooth hv m t v),
        ae_restrict_mem dom.isOpen.measurableSet] with x hx ho
      rw [Function.comp_apply, hx, A.agrees]
      exact (hg t x).unique (((Sobolev.smooth v).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (t:ℝ) (A.trajectory t b x ho))
    rw [← he]
    exact hd t

theorem forward_derivative (m : ℕ) (b t : I) (v : State dom (m+1)) :
    HasDerivWithinAt (fun r => (A.spatial m).op b (A.flow.transport.clip r)
        (lower dom m (m+1) (Nat.le_succ m) v))
      ((A.spatial m).op b t (A.advection hv m t v)) (Icc 0 S) t :=
  Kernel.derivative_of_dense (A.spatial m) (lower dom m (m+1) (Nat.le_succ m))
    (A.advection hv m) (A.advection_strong hv m) b (ofSmooth dom (m+1))
    (Sobolev.dense dom (m+1)) (A.pull_derivative hv m b) t v

theorem eulerian_derivative (m : ℕ) {N : Perturbation S (State dom m)}
    {x : State dom m} {g : C(I, State dom m)} {s : I} {w : I → State dom m}
    (h : (A.spatial m).Mild N x g s w) (t : I) (y : State dom (m+1))
    (he : w t = lower dom m (m+1) (Nat.le_succ m) y) :
    HasDerivWithinAt (fun r => w (A.flow.transport.clip r))
      (g t - N.op t (w t) - A.advection hv m t y) (Icc 0 S) t := by
  refine h.eulerian_derivative (A.spatial_laws m) t ?_
  rw [he]
  have hd := A.forward_derivative hv m t t y
  rw [(A.spatial_laws m).diag] at hd
  exact hd

end Planar.Linearised.Wall.Operators
