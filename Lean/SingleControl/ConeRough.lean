module
public import SingleControl.ConeStreamTests

/-! # Endpoint well-posedness and Lipschitz dependence for rough wall data -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 700000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {h : Domain Ω Γ} {f : Lp (H Ω) 2 (time T)} {g g' : Lp (H1 Ω) 2 (time T)}
variable {Z : ℝ → H Ω} {L : ℝ → Scalar Ω →L[ℝ] H Ω}
  {ψ : Plane → ℝ} {z : X Ω}

/-- The velocity equation with tangential trace-dual data and an
arbitrary prescribed spatially and temporally bounded field. -/
def Solution (l : VelocityInterpolation Ω K) (ν : ℝ) (x : H Ω)
    (Z : ℝ → H Ω) (f : Lp (H Ω) 2 (time T)) (g : Lp (H1 Ω) 2 (time T))
    (w : V Ω T) (U : ℝ → H Ω) : Prop :=
  TraceInput Ω T g ∧ ∃ L B, Multiplies T Z L ∧ Transported (T := T) B L ∧
    WallPath l ν x B f g w U

theorem solve (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hz : Velocity T M Z) (hM : 0 ≤ M) (f : Lp (H Ω) 2 (time T))
    (hg : TraceInput Ω T g) : ∃ w U, Solution l ν x Z f g w U := by
  refine (hz.transport hM h.isOpen).elim ?_
  intro L hl
  refine hl.elim ?_
  intro B hb
  refine (wall_exists h hν hT l hx hb.2.2 f g).elim ?_
  intro w hw
  exact hw.elim fun U hu => ⟨w,U,hg,L,B,hb.1,hb.2.1,hu⟩

theorem Solution.path (a : Solution l ν x Z f g w U)
    (hl : Multiplies T Z L) (ht : Transported B L) :
    WallPath l ν x B f g w U := by
  refine a.2.elim ?_
  intro L' hl'
  refine hl'.elim ?_
  intro B' hb
  exact (hb.2.1.unique ht hb.1 hl) ▸ hb.2.2

theorem Solution.unique (a : Solution l ν x Z f g w U)
    (b : Solution l ν x Z f g v W) (h : Domain Ω Γ) (hν : 0 < ν)
    (hz : Velocity T M Z) (hM : 0 ≤ M) :
    EqOn U W (Icc 0 T) ∧ w = v := by
  refine (hz.transport hM h.isOpen).elim ?_
  intro L hl
  refine hl.elim ?_
  intro B hb
  exact wall_unique (a.path hb.1 hb.2.1) (b.path hb.1 hb.2.1) h hν hb.2.2

/-- The solution map in the tangential trace-dual norm is Lipschitz
on bounded sets of inputs. The estimate holds at every time. -/
theorem trace_continuity (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (l : VelocityInterpolation Ω K) (x : H Ω) (M R : ℝ) (hM : 0 ≤ M)
    (f : Lp (H Ω) 2 (time T)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Z : ℝ → H Ω, Velocity T M Z →
      ∀ g g' : Lp (H1 Ω) 2 (time T), ‖g'‖ ≤ R →
      ∀ (w v : V Ω T) (U W : ℝ → H Ω), Solution l ν x Z f g w U →
        Solution l ν x Z f g' v W → ∀ t ∈ Icc 0 T,
          ‖U t-W t‖ + ‖w-v‖ ≤ C * ‖g-g'‖ := by
  refine (wall_stability h hT hν l x (M * ‖curl Ω‖) R f).elim ?_
  intro C hC
  refine ⟨C,hC.1,?_⟩
  intro Z hz g g' hg w v U W a b
  refine (hz.transport hM h.isOpen).elim ?_
  intro L hl
  refine hl.elim ?_
  intro B hb
  exact hC.2 B hb.2.2 g g' hg w v U W (a.path hb.1 hb.2.1) (b.path hb.1 hb.2.1)

theorem Solution.stream (a : Solution l ν x Z f g w U)
    (t : ℝ) (hs : t ∈ Icc 0 T)
    (hz : ⇑(val Ω z) =ᵐ[volume.restrict Ω] turn ∘ gradient ψ) :
    ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l ν f w r z +
        ν * dualInput Ω (g r) (tangent Ω z) -
        (∫ y in Ω, ⟪gradient ψ y, curl Ω (w r) y • Z r y⟫_ℝ) := by
  refine a.2.elim ?_
  intro L hl
  refine hl.elim ?_
  intro B hb
  refine (hb.2.2.equation t hs z).trans (congrArg (⟪val Ω z,x⟫_ℝ + ·)
    (interval_congr ?_ hs))
  filter_upwards [hb.2.1.stream hb.1 w hz] with r hr
  exact congrArg (fun u => velocityRHS l ν f w r z +
    ν * dualInput Ω (g r) (tangent Ω z) + u) hr
end SingleControl.Cone.Rough
