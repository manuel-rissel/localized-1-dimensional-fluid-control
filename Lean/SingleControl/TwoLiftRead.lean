module
public import SingleControl.TwoLiftGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strong motion underlying a terminal vorticity readout -/
@[expose] public noncomputable section
namespace SingleControl.TwoLift
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {h : Domain Ω Γ}
  {T : ℝ} {Y : H Ω} {x : Scalar Ω} {F G P J D : ℝ → H Ω}
  {α a b : ℝ → ℝ} {W Z : ℝ → Scalar Ω} {z₀ z₁ : Scalar Ω} {D₀ D₁ : H Ω}
  {ζ₀ ζ₁ : Plane → ℝ} {g : Signals c T}


variable {f : Reset.Drive Ω T} {w : Scalar Ω}

theorem read_motion_of_ae (h : Domain Ω Γ) (hY : ProfileLift p Y) (hT : 0 < T)
    (hα : Continuous α) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁)
    (ho : OnWall c ζ₀) (hu : OnWall c ζ₁) (hg : PairTrace c ζ₀ ζ₁ a b g)
    (hf : ⇑f =ᵐ[time T] F)
    (hv : JointWall.Reads h Y (Reset.recover h x) f α g w) :
    ∃ W G P, Motion h Y T x F α a b (read h h₀.continuous) (read h h₁.continuous)
      (read h (smooth_gradient h₀).continuous) (read h (smooth_gradient h₁).continuous) W G P ∧
      W T = w := by
  obtain ⟨W,G,P,u⟩ := motion h hY hT x ((Lp.memLp f).ae_eq hf) hα ha hb h₀ h₁
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  obtain ⟨_,_,hy⟩ := hY.velocity h hα T
  obtain ⟨v,_,hs⟩ := (u.strong h₀ h₁ ho hu hg).rough l hf hy
  have he : recovered h W 0 = (Reset.recover h x).val := by
    rw [recovered,u.initial]
    rfl
  rw [he] at hs
  have hw : JointWall.Reads h Y (Reset.recover h x) f α g (W T) :=
    ⟨K,l,v,_,hs,rfl⟩
  exact ⟨W,G,P,u,hw.unique hv hY hα hT.le⟩

/-- The diffusion graph is relative to both ambient lifts, which can
vanish or coincide. The traces are unrestricted at the right endpoint. -/
theorem read_motion (h : Domain Ω Γ) (hY : ProfileLift p Y) (hT : 0 < T)
    (hα : Continuous α) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁)
    (ho : OnWall c ζ₀) (hu : OnWall c ζ₁) (hg : PairTrace c ζ₀ ζ₁ a b g)
    (hv : JointWall.Reads h Y (Reset.recover h x) f α g w) :
    ∃ W G P, Motion h Y T x f α a b (read h h₀.continuous) (read h h₁.continuous)
      (read h (smooth_gradient h₀).continuous) (read h (smooth_gradient h₁).continuous) W G P ∧
      W T = w :=
  read_motion_of_ae h hY hT hα ha hb h₀ h₁ ho hu hg .rfl hv

end SingleControl.TwoLift
