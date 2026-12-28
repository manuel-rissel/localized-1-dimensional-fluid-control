module
public import SingleControl.MeshSampledRead
public import SingleControl.PulseLocalFixed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Linking a continuous energy slice to the pre-jump value -/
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

variable {s : Pulse.Slot} {B a : ℝ} {Z V₀ : ℝ → Scalar (interior E)}
  {Y₀ : ℝ → H (interior E)} (k : Slice dom s a B Z V₀ Y₀)

include k in
theorem slice_agrees (ha : 0 ≤ a) (t : ℝ) (ht : t ∈ s.window) :
    Z t = k.prior (t-origin s a) := by
  have hr : t-origin s a ∈ Ioo 0 (span s a) := by
    unfold origin span
    constructor <;> linarith [ht.1,ht.2]
  rw [k.agrees _ hr,add_sub_cancel]

include k in
theorem slice_measurable (ha : 0 ≤ a) :
    AEStronglyMeasurable Z (volume.restrict (Flux.times s.stop s.r)) := by
  have hm : MapsTo (fun t => t-origin s a) (Flux.times s.stop s.r) (Icc 0 (span s a)) := by
    intro t ht
    unfold origin span
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ((k.lift.old.comp (continuous_id.sub continuous_const).continuousOn hm).aestronglyMeasurable measurableSet_Icc).congr ?_
  rw [Flux.times,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (slice_agrees k ha t ht).symm

include k in
theorem slice_left (ha : 0 ≤ a) :
    Tendsto Z (𝓝[<] s.stop) (𝓝 (k.prior (span s a))) := by
  have hlt : origin s a < s.stop := (sub_le_self _ ha).trans_lt
    (sub_lt_self _ (pow_pos s.pos 2))
  have ht : Tendsto (fun t => t-origin s a) (𝓝[<] s.stop)
      (𝓝[Icc 0 (span s a)] (span s a)) := by
    rw [show span s a = s.stop-origin s a from by unfold origin span; ring]
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.sub continuous_const).tendsto _).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT hlt] with t h
    exact ⟨sub_nonneg.mpr h.1.le,by linarith [h.2]⟩
  have hn : 0 ≤ span s a := add_nonneg ha (sq_nonneg _)
  refine ((k.lift.old _ (right_mem_Icc.mpr hn)).tendsto.comp ht).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self s.stop (pow_pos s.pos 2))] with t h
  exact (slice_agrees k ha t h).symm

end SingleControl.Mesh
