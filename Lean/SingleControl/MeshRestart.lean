module
public import SingleControl.MeshImpulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform accuracy needed at a restart -/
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
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

variable [CompactSpace K] [CompactSpace L]

/-- A common tolerance for perturbing the curl at a restart. The
following endpoint map is merely continuous on all initial data. -/
theorem restart (dom : Domain Ω Γ) (V : C(Data Ω T × L,Scalar Ω))
    (W : C(K × L,Scalar Ω)) (F : C(K,Drive Ω T)) (he : 0 < ε) :
    ∃ δ > 0, ∀ k y z, ‖z-W (k,y)‖ < δ →
      ‖V ((recover dom z,F k),y)-V ((recover dom (W (k,y)),F k),y)‖ < ε := by
  let E : C(Scalar Ω × (K × L),Data Ω T × L) :=
    ⟨fun i => ((recover dom i.1,F i.2.1),i.2.2),
      (((recover dom).continuous.comp continuous_fst).prodMk
        (F.continuous.comp continuous_snd.fst)).prodMk continuous_snd.snd⟩
  let P := (V.comp E).curry
  have h := (isCompact_range W.continuous).uniformContinuousAt_of_continuousAt P
    (fun _ _ => P.continuous.continuousAt) (Metric.dist_mem_uniformity he)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_uniformity_dist.mp h
  refine ⟨δ,hδ,?_⟩
  intro k y z hz
  rw [← dist_eq_norm,dist_comm]
  have h₁ : dist (W (k,y)) z < δ := by rw [dist_comm,dist_eq_norm]; exact hz
  have h₂ : dist (P (W (k,y))) (P z) < ε := hd h₁ (mem_range_self (k,y))
  exact (ContinuousMap.dist_apply_le_dist (k,y)).trans_lt h₂

end SingleControl.Mesh
