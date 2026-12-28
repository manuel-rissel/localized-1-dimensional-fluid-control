module
public import SingleControl.ConeTraceInput

/-! # The variational equation for square-integrable arclength data -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 480000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {h : Domain Ω Γ} {f : Lp (H Ω) 2 (time T)} {g : Signals c T}

def ArcPath (h : Domain Ω Γ) (l : VelocityInterpolation Ω K) (ν : ℝ) (x : H Ω)
    (B : V Ω T →L[ℝ] Load Ω T) (f : Lp (H Ω) 2 (time T))
    (g : Signals c T) (w : V Ω T) (U : ℝ → H Ω) : Prop :=
  WallPath l ν x B f (wallSignal h c T g) w U

theorem arc_exists (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hB : Bounded B M) (f : Lp (H Ω) 2 (time T)) (g : Signals c T) :
    ∃ w U, ArcPath h l ν x B f g w U :=
  wall_exists h hν hT l hx hB f (wallSignal h c T g)

theorem arc_unique (a : ArcPath h l ν x B f g w U)
    (b : ArcPath h l ν x B f g v W)
    (hν : 0 < ν) (hB : Bounded B M) : EqOn U W (Icc 0 T) ∧ w = v :=
  wall_unique (g := wallSignal h c T g) a b h hν hB

theorem arc_stability (h : Domain Ω Γ) (hT : 0 ≤ T) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (x : H Ω) (M R : ℝ)
    (f : Lp (H Ω) 2 (time T)) (c : Arcs Ω Γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ B : V Ω T →L[ℝ] Load Ω T, Bounded B M →
      ∀ g g' : Signals c T, ‖g'‖ ≤ R →
      ∀ (w v : V Ω T) (U W : ℝ → H Ω), ArcPath h l ν x B f g w U →
        ArcPath h l ν x B f g' v W → ∀ t ∈ Icc 0 T,
          ‖U t-W t‖ + ‖w-v‖ ≤ C * ‖g-g'‖ :=
  input_stability h hT hν l x M R ((wallMap Ω T ν).comp (wallSignal h c T)) f

theorem ArcPath.equation (a : ArcPath h l ν x B f g w U)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : X Ω) :
    ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l ν f w r z +
        ν * ⟪g r,traceMap h c (tangent Ω z)⟫_ℝ + B w r z := by
  refine (WallPath.equation (g := wallSignal h c T g)
    a t ht z).trans (congrArg (⟪val Ω z,x⟫_ℝ + ·) (interval_congr ?_ ht))
  filter_upwards [wallSignal_ae h g] with r hr
  exact congrArg (fun y => velocityRHS l ν f w r z + ν * y + B w r z)
    ((congrArg (fun b => dualInput Ω b (tangent Ω z)) hr).trans
      (insertion_eq h (g r) (tangent Ω z)))

theorem ArcPath.smooth_equation (a : ArcPath h l ν x B f g w U)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : X Ω) {u : Plane → Vec}
    (hu : ContDiff ℝ ∞ u) (he : ⇑(val Ω z) =ᵐ[volume.restrict Ω] u) :
    ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l ν f w r z +
        ν * (∫ y in Planar.ArcControl.region c, g r y * tau c u y) + B w r z := by
  refine (a.equation t ht z).trans (congrArg (⟪val Ω z,x⟫_ℝ + ·) (interval_congr ?_ ht))
  exact Eventually.of_forall fun r => congrArg
    (fun y => velocityRHS l ν f w r z + ν * y + B w r z)
    ((insertion_eq h (g r) (tangent Ω z)).symm.trans
      (smooth_pairing h (g r) hu he))
end SingleControl.Cone.Rough
