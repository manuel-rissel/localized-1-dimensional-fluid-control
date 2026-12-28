module

public import Planar.Linearised.WallDerivativeSpace

/-! # Spatial advection by a smooth tangent velocity

Multiplication by the two velocity components follows differentiation.
The formula on the completion uses the actual first weak derivative.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev (State Smooth ofSmooth lower scalar partialD)
open scoped ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 700000

namespace Sobolev

def spatialTerm (dom : Domain Ω Γ) (S : ℝ) {a : ℝ → Plane → ℝ}
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (m : ℕ) (e : Plane) (t : Time S) :
    State dom (m+1) →L[ℝ] State dom m :=
  ((multiplier_ae dom S ha m).choose.op t).comp (partialD dom m e)

theorem spatialTerm_strong (dom : Domain Ω Γ) (S : ℝ) {a : ℝ → Plane → ℝ}
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (m : ℕ) (e : Plane) :
    Continuous (fun p : Time S × State dom (m+1) => spatialTerm dom S ha m e p.1 p.2) :=
  (multiplier_ae dom S ha m).choose.strong.comp
    (continuous_fst.prodMk ((partialD dom m e).continuous.comp continuous_snd))

theorem spatialTerm_ae (dom : Domain Ω Γ) (S : ℝ) {a : ℝ → Plane → ℝ}
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (m : ℕ) (e : Plane) (t : Time S) (v : State dom (m+1)) :
    ∀ᵐ x ∂μΩ, scalar dom m (spatialTerm dom S ha m e t v) x =
      a t x * scalar dom m (partialD dom m e v) x :=
  (multiplier_ae dom S ha m).choose_spec t (partialD dom m e v)

end Sobolev

namespace Operators

variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))

def advection (m : ℕ) (t : Time S) : State dom (m+1) →L[ℝ] State dom m :=
  Sobolev.spatialTerm dom S (a := fun t x => (V t x).1) hv.fst m (1,0) (A.flow.transport.clip t) +
  Sobolev.spatialTerm dom S (a := fun t x => (V t x).2) hv.snd m (0,1) (A.flow.transport.clip t)

theorem advection_strong (m : ℕ) :
    Continuous (fun p : Time S × State dom (m+1) => A.advection hv m p.1 p.2) := by
  simp only [advection, Kernel.clip_eq, add_apply]
  exact (Sobolev.spatialTerm_strong dom S (a := fun t x => (V t x).1) hv.fst m (1,0)).add
    (Sobolev.spatialTerm_strong dom S (a := fun t x => (V t x).2) hv.snd m (0,1))

theorem advection_ae (m : ℕ) (t : Time S) (v : State dom (m+1)) :
    ∀ᵐ x ∂μΩ, scalar dom m (A.advection hv m t v) x =
      (V t x).1 * scalar dom m (partialD dom m (1,0) v) x +
      (V t x).2 * scalar dom m (partialD dom m (0,1) v) x := by
  let X := Sobolev.spatialTerm dom S (a := fun t x => (V t x).1) hv.fst m (1,0) t v
  let Y := Sobolev.spatialTerm dom S (a := fun t x => (V t x).2) hv.snd m (0,1) t v
  rw [advection, Kernel.clip_eq, add_apply, map_add]
  filter_upwards [Sobolev.spatialTerm_ae dom S (a := fun t x => (V t x).1) hv.fst m (1,0) t v,
    Sobolev.spatialTerm_ae dom S (a := fun t x => (V t x).2) hv.snd m (0,1) t v,
    Lp.coeFn_add (scalar dom m X) (scalar dom m Y)] with x hx hy hs
  exact hs.trans (congrArg₂ (· + ·) hx hy)

theorem advection_smooth (m : ℕ) (t : Time S) (v : Smooth) :
    ∀ᵐ x ∂μΩ, scalar dom m (A.advection hv m t (ofSmooth dom (m+1) v)) x =
      fderiv ℝ v.val x (V t x) := by
  have h := A.advection_ae hv m t (ofSmooth dom (m+1) v)
  rw [Sobolev.partialD_smooth, Sobolev.partialD_smooth] at h
  filter_upwards [h, Sobolev.scalar_ae dom m (Sobolev.differentiate (1,0) v),
    Sobolev.scalar_ae dom m (Sobolev.differentiate (0,1) v)] with x hx h₁ h₂
  rw [hx,h₁,h₂]
  have he : (V t x).1 • ((1,0) : Plane) + (V t x).2 • ((0,1) : Plane) = V t x := by
    ext <;> simp
  have hL := congrArg (fderiv ℝ v.val x) he
  rw [map_add,map_smul,map_smul] at hL
  exact hL

end Operators
end Planar.Linearised.Wall
