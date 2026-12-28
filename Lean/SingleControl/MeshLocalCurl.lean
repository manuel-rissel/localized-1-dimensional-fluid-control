module
public import SingleControl.MeshSamples
public import SingleControl.TwoLiftPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical vorticity in the full interval preceding a jump -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

open SingleControl.TwoLift
open Planar.WallData (read)
variable {ζ₀ ζ₁ : Plane → ℝ} {A₀ A₁ : ℝ → ℝ}

theorem LocalPath.curl (h : LocalPath dom Y a b (recover dom z) f α g U)
    (hY : ProfileLift p Y) (hab : a < b) (hc : Continuous α)
    (ha : ContDiff ℝ ∞ A₀) (hb : ContDiff ℝ ∞ A₁)
    (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁)
    (ho : OnWall c ζ₀) (hu : OnWall c ζ₁)
    (hg : ∀ᵐ t ∂time (b-a), ⇑(g (a+t)) =ᵐ[Cone.Inlet.ds c]
      fun y => A₀ t * ζ₀ (c.ξ y) + A₁ t * ζ₁ (c.ξ y)) :
    ∃ W G P, TwoLift.Motion dom Y (b-a) z (fun t => f (a+t)) (fun t => α (a+t))
      A₀ A₁ (read dom h₀.continuous) (read dom h₁.continuous)
      (read dom (smooth_gradient h₀).continuous) (read dom (smooth_gradient h₁).continuous)
      W G P ∧ ∀ t ∈ Icc a b, vorticity Ω U t = W (t-a) := by
  obtain ⟨f',g',hf,hg',N,l,v,hv⟩ := h
  have hα : Continuous (fun t => α (a+t)) := hc.comp (continuous_const.add continuous_id)
  have hpair : PairTrace c ζ₀ ζ₁ A₀ A₁ g' := by
    filter_upwards [hg',hg] with t ht ht'
    rwa [ht]
  obtain ⟨W,G,P,hW⟩ := TwoLift.motion dom hY (sub_pos.mpr hab) z
    ((Lp.memLp f').ae_eq hf) hα ha hb h₀ h₁
  obtain ⟨_,hM,hv'⟩ := hY.velocity dom hα (b-a)
  have hx : recovered dom W 0 = (recover dom z).val := by
    rw [recovered,hW.initial]
    rfl
  rw [← hx] at hv
  have hh := ((hW.strong h₀ h₁ ho hu hpair).agreement hf hv' hM zero_lt_one hv).1
  refine ⟨W,G,P,hW,?_⟩
  intro t ht
  have he := hh (show t-a ∈ Icc 0 (b-a) from
    ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩)
  change U (a+(t-a)) = recovered dom W (t-a) at he
  rw [add_sub_cancel] at he
  exact vorticity_recovered dom he

end SingleControl.Mesh
