module
public import SingleControl.JointWallNorm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Continuity of the drift as an operator on the energy space -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


theorem drift_continuous (dom : Domain Ω Γ) (hY : ProfileLift m Y)
    (hA : Continuous (fun i : K × ℝ => A i.1 i.2))
    {B : K → Drift Ω d} {L : K → ℝ → Scalar Ω →L[ℝ] H Ω}
    (hL : ∀ k, Multiplies d (fun t => A k t • Y) (L k))
    (hB : ∀ k, Transported (B k) (L k)) : Continuous B := by
  obtain ⟨R,hR,hy⟩ := harmonic_bound dom hY
  let F : C(K × Icc 0 d,ℝ) := ⟨fun i => A i.1 i.2.val,
    hA.comp (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (F.curry.continuous.tendsto p)
  have ht' : Tendsto (fun q =>
      ‖curl Ω‖ * (‖F.curry q - F.curry p‖ * R) * ‖val Ω‖) (𝓝 p) (𝓝 0) := by
    simpa using ((ht.mul_const R).const_mul ‖curl Ω‖).mul_const ‖val Ω‖
  exact squeeze_zero (fun _ => norm_nonneg _) (fun q =>
    transport_delta (hL q) (hL p) (hB q) (hB p) hR hy (norm_nonneg _)
      (fun t ht => (F.curry q - F.curry p).norm_coe_le_norm ⟨t,ht⟩)) ht'

set_option maxHeartbeats 1700000 in
theorem drifts (dom : Domain Ω Γ) (hY : ProfileLift m Y) [CompactSpace K]
    (hA : Continuous (fun i : K × ℝ => A i.1 i.2)) (d : ℝ) :
    ∃ M ≥ 0, ∃ (B : K → Drift Ω d) (L : K → ℝ → Scalar Ω →L[ℝ] H Ω), Continuous B ∧
      ∀ k, Multiplies d (fun t => A k t • Y) (L k) ∧ Transported (B k) (L k) ∧
        Cone.Rough.Bounded (B k) M := by
  obtain ⟨R,hR,hv,_⟩ := harmonic_family dom hY hA d
  have ht (k) : ∃ L, ∃ B : Drift Ω d, Multiplies d (fun t => A k t • Y) L ∧
      Transported B L ∧ Cone.Rough.Bounded B (R*‖curl Ω‖) :=
    (hv k).transport hR dom.isOpen
  choose L B hL hB hb using ht
  refine ⟨R*‖curl Ω‖,mul_nonneg hR (curl Ω).opNorm_nonneg,B,L,?_,fun k => ⟨hL k,hB k,hb k⟩⟩
  exact drift_continuous (B := B) (L := L) dom hY hA hL hB

end SingleControl.JointWall
