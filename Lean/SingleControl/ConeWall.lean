module
public import SingleControl.ConeWallMap
public import SingleControl.ConeQuotient
public import SingleControl.ConeObservation
public import SingleControl.ConeTransport

/-! # The velocity equation with dual tangential wall inputs -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 740000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}


variable {f : Lp (H Ω) 2 (time T)} {g : Lp (H1 Ω) 2 (time T)}

def WallPath (l : VelocityInterpolation Ω K) (ν : ℝ) (x : H Ω)
    (B : V Ω T →L[ℝ] Load Ω T) (f : Lp (H Ω) 2 (time T))
    (g : Lp (H1 Ω) 2 (time T)) (w : V Ω T) (U : ℝ → H Ω) : Prop :=
  Path l ν x w (source (wallMap Ω T ν) f g+B w) U

theorem wall_exists (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hB : Bounded B M) (f : Lp (H Ω) 2 (time T)) (g : Lp (H1 Ω) 2 (time T)) :
    ∃ w U, WallPath l ν x B f g w U :=
  exists_path h hν hT l hx hB (source (wallMap Ω T ν) f g)

theorem wall_unique (a : WallPath l ν x B f g w U)
    (b : WallPath l ν x B f g v W) (h : Domain Ω Γ)
    (hν : 0 < ν) (hB : Bounded B M) : EqOn U W (Icc 0 T) ∧ w = v :=
  unique (F := source (wallMap Ω T ν) f g) a b h hν hB

theorem wall_stability (h : Domain Ω Γ) (hT : 0 ≤ T) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (x : H Ω) (M R : ℝ) (f : Lp (H Ω) 2 (time T)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ B : V Ω T →L[ℝ] Load Ω T, Bounded B M →
      ∀ g g' : Lp (H1 Ω) 2 (time T), ‖g'‖ ≤ R →
      ∀ (w v : V Ω T) (U W : ℝ → H Ω), WallPath l ν x B f g w U →
        WallPath l ν x B f g' v W → ∀ t ∈ Icc 0 T,
          ‖U t-W t‖ + ‖w-v‖ ≤ C * ‖g-g'‖ :=
  input_stability h hT hν l x M R (wallMap Ω T ν) f

theorem wallMap_ae (ν : ℝ) (g : Lp (H1 Ω) 2 (time T)) :
    ∀ᵐ r ∂time T, ∀ z, wallMap Ω T ν g r z = ν * ⟪tangent Ω z,g r⟫_ℝ :=
  (wall_map Ω T ν).choose_spec g

theorem WallPath.equation (a : WallPath l ν x B f g w U)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : X Ω) :
    ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l ν f w r z + ν * dualInput Ω (g r) (tangent Ω z) + B w r z := by
  refine (Path.source_equation (A := wallMap Ω T ν) (f := f) (g := g)
    (B := B) a t ht z).trans (congrArg (⟪val Ω z,x⟫_ℝ + ·) (interval_congr ?_ ht))
  filter_upwards [wallMap_ae ν g] with r hr
  exact congrArg (fun y => velocityRHS l ν f w r z + y + B w r z)
    ((hr z).trans (congrArg (ν * ·) (dual_eval (g r) z).symm))

/-- Each tangential dual signal gives a solution whose wall term
descends isometrically to the tangential trace quotient almost everywhere. -/
theorem trace_exists (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hB : Bounded B M) (f : Lp (H Ω) 2 (time T))
    (hg : TraceInput Ω T g) :
    (∃ w U, WallPath l ν x B f g w U) ∧
    ∀ᵐ r ∂time T, ∃ G : (H1 Ω ⧸ kernelTau Ω) →L[ℝ] ℝ,
      ‖G‖ = ‖g r‖ ∧ ∀ j, dualInput Ω (g r) j = G (Submodule.Quotient.mk j) := by
  refine ⟨wall_exists h hν hT l hx hB f g,?_⟩
  filter_upwards [hg] with r hr
  rw [← (dualInput Ω).norm_map (g r)]
  exact (trace_dual _).mp hr
end SingleControl.Cone.Rough
