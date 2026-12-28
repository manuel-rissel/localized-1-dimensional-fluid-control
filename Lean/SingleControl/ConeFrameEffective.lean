module
public import SingleControl.ConeFrameFunctional

/-! # The effective Cartesian load as a boundary input in the velocity equation -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 600000

variable {L δ : ℝ} {f : Frame L} {A E Γ : Set Plane} {c : Arcs (interior A) Γ}
  {dom : Domain (interior A) Γ}
variable {θ : ℝ} {p : Densities c} {φ : ℝ → ℝ} {Y : Plane → Plane}
  {m : ℕ} {d : ListData m}

/-- A finite sum of responses on the active time interval. -/
def ActiveSum {Ω : Set Plane} {c : Arcs Ω Γ} {T : ℝ} (d : ListData m)
    (x y : ℝ) (a : Fin m → Rough.BoundaryData c) (g : Signals c T) : Prop :=
  ⇑g =ᵐ[time T] (Ioc x y).indicator fun t => ∑ j, d.rate j t • a j

section
variable {Ω : Set Plane} {c : Arcs Ω Γ} {T x y : ℝ}
  {a : Fin m → Rough.BoundaryData c} {g : Signals c T}

private theorem sum_eval (h : Domain Ω Γ) (z : X Ω)
    (a : Fin m → Rough.BoundaryData c) (t : ℝ) :
    Pulse.Cartesian.wallLoad d (fun j => functional h (a j)) x y t (curl Ω z) =
      ⟪(Ioc x y).indicator (fun r => ∑ j, d.rate j r • a j) t,traceMap h c (tangent Ω z)⟫_ℝ := by
  by_cases ht : t ∈ Ioc x y
  · simp [Pulse.Cartesian.wallLoad,ht,functional_curl,
      sum_inner,real_inner_smul_left]
  · simp [Pulse.Cartesian.wallLoad,ht]

theorem ActiveSum.effective (hg : ActiveSum d x y a g) (h : Domain Ω Γ) :
    Effective d (fun j => functional h (a j)) x y (wallMap Ω T 1 (wallSignal h c T g)) := by
  filter_upwards [wallMap_ae 1 (wallSignal h c T g),wallSignal_ae h g,hg]
    with t ht hw he
  intro z
  rw [ht z,one_mul,← dual_eval,hw,insertion_eq,he,sum_eval]

theorem ActiveSum.eq (hg : ActiveSum d x y a g) (h : Domain Ω Γ)
    {G : Load Ω T} (he : Effective d (fun j => functional h (a j)) x y G) :
    G = wallMap Ω T 1 (wallSignal h c T g) := by
  apply Lp.ext
  filter_upwards [he,hg.effective h] with t ht hs
  exact ContinuousLinearMap.ext fun z => (ht z).trans (hs z).symm

theorem load_add (h : Domain Ω Γ) (ν : ℝ) (b : Lp (H Ω) 2 (time T)) (g₀ : Signals c T) :
    Rough.wallLoad h ν b (g₀+g) = Rough.wallLoad h ν b g₀ + wallMap Ω T ν (wallSignal h c T g) := by
  have hs : wallMap Ω T ν (wallSignal h c T (g₀+g)) =
      wallMap Ω T ν (wallSignal h c T g₀) + wallMap Ω T ν (wallSignal h c T g) :=
    ((wallMap Ω T ν).comp (wallSignal h c T)).map_add g₀ g
  exact (congrArg (body Ω T b + ·) hs).trans (add_assoc _ _ _).symm

end

variable {T x y K : ℝ} {a : Fin m → Rough.BoundaryData c} {g g₀ : Signals c T}
  {D : Fin m → Scalar (interior A) →L[ℝ] ℝ} {G : Load (interior A) T}
  {l : VelocityInterpolation (interior A) K} {u : H (interior A)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}
  {b : Lp (H (interior A)) 2 (time T)}
  {w : V (interior A) T} {U : ℝ → H (interior A)}

/-- Identify the limiting variational equation with the nonlinear
arclength problem, allowing a simultaneous background and body force. -/
theorem AlignedFrame.path (r : AlignedFrame f c θ)
    {tube : Tube f A E δ} (h : Domain (interior A) Γ)
    (hY : InletFlux p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (ha : ∀ j, Generated p φ d j (a j)) (hg : ActiveSum d x y a g)
    (hd : ∀ j, WallFunctional tube Y d (fun _ => fullTrace f θ φ) j (D j))
    (he : Effective d D x y G)
    (hw : Path l 1 u w (Rough.wallLoad h 1 b g₀ + G + B w) U) :
    ArcPath h l 1 u B b (g₀+g) w U := by
  have hD : D = fun j => functional h (a j) :=
    funext fun j => (r.functional_iff tube h hY hφ (ha j)).mp (hd j)
  subst D
  have hG := hg.eq h he
  change Path l 1 u w (Rough.wallLoad h 1 b (g₀+g) + B w) U
  exact (congrArg (fun H => Path l 1 u w (H+B w) U)
    ((congrArg (Rough.wallLoad h 1 b g₀ + ·) hG).trans (load_add h 1 b g₀).symm)).mp hw

end SingleControl.Cone.Rough
