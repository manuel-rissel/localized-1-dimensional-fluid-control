module
public import SingleControl.PulseArc
public import SingleControl.PulseCoordinates

/-! # Cell assumptions in the ambient velocity space -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart.Arc
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path)
open Planar.WallData (Wall)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {c : Wall dom}
  {T b d M B δ : ℝ} {q : ℝ → ℝ} {f : Frame c.L} {tube : Tube f A E δ}
  {s : Switched.Stream} {v : H1 (interior A)}
variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
variable {u : Series c T b M d q h p}
open SingleControl.AppendixWall (Correction)
open SingleControl.ImpulseData.Coordinates
variable {a : Bounds u f s v B} {hc : c.path = f.point}
  {η : Type} [Fintype η] {K : ℝ} {l : VelocityInterpolation (interior A) K}
  {G₀ : Lp (H (interior A)) 2 (time T)} {Z : Correction c.L T}

/-- Both moments in physical variables. No auxiliary multipliers,
coordinate paths, independence or basis hypothesis is required. -/
structure Physical (a : Bounds u f s v B) (tube : Tube f A E δ) (hc : c.path = f.point)
    (η : Type) [Fintype η] (G₀ : Lp (H (interior A)) 2 (time T)) (Z : Correction c.L T) where
  fields : η → Plane → Plane
  continuous : ∀ j, ContinuousOn (fields j) (closure (interior A))
  displacement : ∀ n, κ n × Fin m → H (interior A)
  fixed : ∀ n i, displacement n i ∈ Submodule.span ℝ (range (samples dom continuous))
  bound : ℝ
  uniform : ∀ n i, ‖displacement n i‖ ≤ bound
  expansion : TestExpansion A h displacement
    (fun n i => ((u.plan n).motion i).S) (fun n i => ((u.plan n).motion i).F)
  velocity : ℕ → Lp (H (interior A)) 2 (time T)
  first : ∀ n, FirstIdentity (u.plan n).cell (u.plan n).normal (v.val 0)
    (displacement n) (velocity n)
  strong : Tendsto velocity atTop (𝓝 G₀)
  wall : ∀ n, κ n → Calibration.Wall c.L
  trace : ℕ → Correction c.L T
  step : ∀ n, StepWall (u.plan n).cell (wall n) (trace n)
  packet : Incoming f A h wall (incoming a tube hc)
  weak : ∀ H : Correction c.L T →L[ℝ] ℝ,
    Tendsto (fun n => H (trace n)) atTop (𝓝 (H Z))

theorem Terminal.physical {S : Submodule ℝ (H (interior A))}
    {z : Lp S 2 (time T)} (h₀ : Terminal a tube hc l S.subtype z Z)
    (hz : paths S T z = G₀) :
    Terminal a tube hc l (LinearMap.id : H (interior A) →ₗ[ℝ] H (interior A)) G₀ Z := by
  refine ⟨h₀.1,?_⟩
  refine h₀.2.elim fun H₀ h₁ => h₁.elim fun D h₂ => h₂.elim fun w h₃ =>
    h₃.elim fun U h₄ => h₄.elim fun y hy => ?_
  refine ⟨H₀,D,w,U,y,?_,hy.2⟩
  filter_upwards [paths_ae z,hy.1] with t he ht
  rw [← hz,LinearMap.id_apply,he]
  exact ht

end SingleControl.PulseRestart.Arc
