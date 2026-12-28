module
public import SingleControl.MeshSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From the local lifted equations to sampling for a physical cut -/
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

open Real
open SingleControl.Pulse.Cartesian.LocalPath (ResidualCost Fits sampleFactor)

variable (m : Material dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁)
  (op : PassageBounds dom Q σ D₁ h C)

include m in
theorem Material.samples {B D : ℝ}
    (hγ : γ ≤ 1) (ha : 0 ≤ B) (hD : ResidualCost dom C C D) (hs : Fits γ B D C h)
    (k : ∀ i, Slice dom (σ i) (γ*h) B (remainder σ D₁ (vorticity (interior E) U))
      (D₁ i) (fun t => A₀ t • Y))
    (hl : ∀ i, Tendsto (remainder σ D₁ (vorticity (interior E) U))
      (𝓝[<] (σ i).stop) (𝓝 (old σ r D₁ i))) :
    ∃ S, Sampled σ D₁ U r S γ h (sampleFactor γ B) := by
  have hg := mul_pos m.schedule.gap m.schedule.step
  choose S hS using fun i => (k i).peak hg.le
  refine ⟨S,fun i => ?_,fun i => (hS i).2.2.2,fun i => ?_⟩
  · obtain ⟨W,hW⟩ := m.path i
    have hsub := slot_in_time m.packed i
    have hv := hD _ _ (σ i).pos ((m.radius i).trans hs.1) _ W hW _
      (m.drift.measurable.mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub m.drift.bound)
      (S i) (hS i).1 _ (slice_measurable (k i) hg.le) (hS i).2.2.2
    have ht : B*span (σ i) (γ*h) ≤ 1/16 :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (pow_le_pow_left₀ (σ i).pos.le (m.radius i) 2)) ha).trans hs.2.2
    have hj := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (m.radius i))
      (sq_nonneg D)).trans hs.2.1
    have he := m.schedule.gap
    exact (k i).sampled hg ht (hS i).2.1 hv hj (inv_nonneg.mpr he.le)
      (by rw [← mul_assoc,inv_mul_cancel₀ he.ne',one_mul])
      (mul_le_of_le_one_left m.schedule.step.le hγ)
  have he := tendsto_nhds_unique (hl i) (slice_left (k i) hg.le)
  rw [he]
  exact (hS i).2.2.1

end SingleControl.Mesh
