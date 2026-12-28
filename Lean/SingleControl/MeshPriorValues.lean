module
public import SingleControl.MeshSampledRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Left velocities and energy at sampling times -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Passive (pairing)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {dom : Domain (interior E) Γ}
  {c : Arcs (interior E) Γ} {p : Densities c} {Y : H (interior E)}
  {Q : Scalar (interior E) →L[ℝ] Scalar (interior E)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {T Δ γ h C κ R : ℝ}
  {α A₀ : ℝ → ℝ} {g g₀ : Signals c T} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {b₁ b₂ : Fin n → ℝ → ℝ}
  {D₁ : Fin n → ℝ → Scalar (interior E)} {L₁ : Fin n → ℝ → H (interior E)}
  {f : Drive (interior E) T} {x : Solenoidal (interior E)}
  {q : Scalar (interior E)} {l : VelocityInterpolation (interior E) R}
  {r : Fin n → Scalar (interior E)} {U : ℝ → H (interior E)}
  {u : ℝ → X (interior E)} {S : Fin n → ℝ}
  {M N : ℝ → Scalar (interior E) →L[ℝ] H (interior E)}
  {P : V (interior E) T →L[ℝ] Load (interior E) T}

structure PriorValues {G : Load (interior E) T}
    (d : Calibration.Cut dom T Δ γ h κ C σ l G P) : Prop where
  estimate : ∀ i, ‖d.old i‖ ≤ d.S i
  limits : ∀ i w, Tendsto (fun t => ⟪Calibration.without dom σ d.Q d.U t,
    Pulse.Cartesian.recover dom w⟫_ℝ) (𝓝[<] (ends σ i))
    (𝓝 ⟪Pulse.Cartesian.recover dom (d.old i),Pulse.Cartesian.recover dom w⟫_ℝ)

theorem Before.velocity_limit {i : Fin n}
    (hb : Before dom Y 0 x f α g Q (ends σ) r U i) :
    Tendsto U (𝓝[<] (σ i).stop) (𝓝 (Pulse.Cartesian.recover dom (r i))) := by
  obtain ⟨_,s,_,_,hs,_,_,_,W,hc,he,hu,_⟩ := hb
  have ht : Tendsto W (𝓝[<] (σ i).stop) (𝓝 (W (σ i).stop)) := by
    apply (hc _ (right_mem_Icc.mpr hs.le)).tendsto.mono_left
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    exact mem_of_superset (Ioo_mem_nhdsLT hs) Ioo_subset_Icc_self
  change W (σ i).stop = Pulse.Cartesian.recover dom (r i) at he
  rw [← he]
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with t h
  exact (hu (Ioo_subset_Ico_self h)).symm

end SingleControl.Mesh
