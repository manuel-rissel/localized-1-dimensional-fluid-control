module
public import SingleControl.TwoLiftRead
public import SingleControl.MeshUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two-trace equation on a pre-jump mesh interval -/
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


variable {f : Reset.Drive Ω T} {w : Scalar Ω} {s e : ℝ} {β : ℝ → ℝ}

/-- The local signal need only agree with the two-profile expression on
this slot. In particular, another amplitude may take over after its end. -/
theorem part_motion_local (h : Domain Ω Γ) (hY : ProfileLift p Y) (hse : s < e)
    (hα : Continuous β) (he : EqOn (fun t => α (s+t)) β (Icc 0 (e-s)))
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁)
    (ho : OnWall c ζ₀) (hu : OnWall c ζ₁)
    (hg : ∀ᵐ t ∂time (e-s), ⇑(g (s+t)) =ᵐ[Cone.Inlet.ds c]
      fun y => a t * ζ₀ (c.ξ y) + b t * ζ₁ (c.ξ y))
    (hv : Mesh.ReadsPart h Y s e (Reset.recover h x) f α g w) :
    ∃ W G P, Motion h Y (e-s) x (fun t => f (s+t)) β a b
      (read h h₀.continuous) (read h h₁.continuous)
      (read h (smooth_gradient h₀).continuous) (read h (smooth_gradient h₁).continuous) W G P ∧
      W (e-s) = w := by
  obtain ⟨F,v,hF,ht,hr⟩ := hv
  refine read_motion_of_ae h hY (sub_pos.mpr hse) hα ha hb h₀ h₁ ho hu ?_ hF
    (Mesh.reads_eq_on hr he)
  filter_upwards [ht,hg] with t hv hgt
  rwa [hv]

/-- Restrict the global signal and force to the local clock. -/
theorem part_motion (h : Domain Ω Γ) (hY : ProfileLift p Y)
    (hs : 0 ≤ s) (hse : s < e) (he : e ≤ T)
    (hα : Continuous α) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁)
    (ho : OnWall c ζ₀) (hu : OnWall c ζ₁) (hg : PairTrace c ζ₀ ζ₁ a b g)
    (hv : Mesh.ReadsPart h Y s e (Reset.recover h x) f α g w) :
    ∃ W G P, Motion h Y (e-s) x (fun t => f (s+t))
      (fun t => α (s+t)) (fun t => a (s+t)) (fun t => b (s+t))
      (read h h₀.continuous) (read h h₁.continuous)
      (read h (smooth_gradient h₀).continuous) (read h (smooth_gradient h₁).continuous) W G P ∧
      W (e-s) = w := by
  have ht : s+(e-s) ≤ T := by rwa [add_sub_cancel]
  exact part_motion_local h hY hse (hα.comp (continuous_const.add continuous_id))
    (fun _ _ => rfl) (ha.comp (contDiff_const.add contDiff_id))
    (hb.comp (contDiff_const.add contDiff_id)) h₀ h₁ ho hu (shift_ae hs ht hg) hv

end SingleControl.TwoLift
