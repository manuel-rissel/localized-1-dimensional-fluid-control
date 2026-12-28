module

public import Planar.Linearised.WallHierarchy
public import Planar.Linearised.WallDerivative
public import Planar.Linearised.WallBoundsCurve

/-! # The Eulerian equation in every bounded-domain Sobolev space -/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable {b : ℝ → Smooth}
local notation "I" => Time S
set_option maxHeartbeats 750000

namespace Sobolev

theorem curve_of_smooth (dom : Domain Ω Γ) (S : ℝ)
    (hb : ContDiff ℝ ∞ (fun p : ℝ × Plane => (b p.1).val p.2)) :
    SmoothCurve dom S b := fun m => (smooth_lift dom m b hb).contDiffOn

def source (hb : SmoothCurve dom S b) (m : ℕ) : C(I,State dom m) :=
  ⟨fun t => ofSmooth dom m (b t),
    (hb m).continuousOn.comp_continuous continuous_subtype_val (fun t => t.property)⟩

def forcing (hb : SmoothCurve dom S b) : C(I,Scalar Ω) :=
  ⟨fun t => scalar dom 0 (source hb 0 t), (scalar dom 0).continuous.comp (source hb 0).continuous⟩

theorem source_scalar (hb : SmoothCurve dom S b) (m : ℕ) (t : I) :
    scalar dom m (source hb m t) = forcing hb t :=
  Lp.ext ((scalar_ae dom m (b t)).trans (scalar_ae dom 0 (b t)).symm)

theorem forcing_ae (hb : SmoothCurve dom S b) (t : I) :
    ⇑(forcing hb t) =ᵐ[volume.restrict Ω] (b t).val := scalar_ae dom 0 _

end Sobolev

namespace Operators
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))

/-- One extra derivative at the time in question suffices. -/
theorem higher_derivative (m : ℕ) (x : State dom m) (g : C(I,State dom m)) (s t : I)
    (y : State dom (m+1))
    (he : scalar dom m (A.higher hv m x g (s,t)) = scalar dom (m+1) y) :
    HasDerivWithinAt (fun r => A.higher hv m x g (s,A.flow.transport.clip r))
      (g t - (A.correction hv m).op t (A.higher hv m x g (s,t)) -
        A.advection hv m t y) (Icc 0 S) t := by
  refine A.eulerian_derivative hv m (A.higher_mild hv m x g s) t y ?_
  apply scalar_injective dom m
  exact he.trans (scalar_lower dom m _ _ y).symm

def orbit (x : Smooth) (hb : SmoothCurve dom S b) (s : I) (m : ℕ) (r : ℝ) : State dom m :=
  A.higher hv m (ofSmooth dom m x) (source hb m) (s,A.flow.transport.clip r)

theorem orbit_scalar (x : Smooth) (hb : SmoothCurve dom S b) (s : I) (m : ℕ) (r : ℝ) :
    scalar dom m (A.orbit hv x hb s m r) =
      A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb) (s,A.flow.transport.clip r) := by
  unfold orbit
  rw [A.higher_scalar hv _ _ _ (forcing hb) (source_scalar hb m),
    show scalar dom m (ofSmooth dom m x) = scalar dom 0 (ofSmooth dom 0 x) from
      Lp.ext ((scalar_ae dom m x).trans (scalar_ae dom 0 x).symm)]

theorem orbit_derivative (x : Smooth) (hb : SmoothCurve dom S b) (s : I) (m : ℕ)
    (r : ℝ) (hr : r ∈ Icc 0 S) :
    HasDerivWithinAt (A.orbit hv x hb s m)
      (ofSmooth dom m (b r) - (A.correction hv m).op (A.flow.transport.clip r)
        (A.orbit hv x hb s m r) -
        A.advection hv m (A.flow.transport.clip r) (A.orbit hv x hb s (m+1) r)) (Icc 0 S) r := by
  have he : scalar dom m (A.orbit hv x hb s m r) = scalar dom (m+1)
      (A.orbit hv x hb s (m+1) r) := by rw [A.orbit_scalar,A.orbit_scalar]
  have ht : A.flow.transport.clip r = ⟨r,hr⟩ := projIcc_of_mem A.flow.time hr
  unfold orbit at he ⊢
  rw [ht] at he ⊢
  exact A.higher_derivative hv m _ _ s ⟨r,hr⟩ _ he

end Operators
end Planar.Linearised.Wall
