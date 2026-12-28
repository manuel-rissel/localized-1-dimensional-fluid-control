module
public import SingleControl.AppendixWallCorrection

/-! # Continuous terminal map on the full space of time-dependent corrections -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ E : Set Plane} {T b N K L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ} {s : Switched.Stream}
  {h : Background (interior A) b T a g} {dom : Domain (interior A) Γ}
  {F : S → Lp (H (interior A)) 2 (time T)} {w : S → Scalar (interior A)}
  {v : H1 (interior A)} {I : S → Inputs (interior A) T}
  {l : VelocityInterpolation (interior A) K} {f : Frame L} {tube : Tube f A E δ}
  {m n : ℕ} {P : Type} [TopologicalSpace P] {φ Q : ℝ → ℝ} {q : Switched.Stream}
  {B : Program P m} {π : S → P} {r ε : ℝ} {hr : 0 < r} {Z : S → X (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

/-- The path solves the full weak equation, with the trace input paired against
the tangential velocity via `Calibration.wallLoad_test`. -/
def Corrected (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (l : VelocityInterpolation (interior A) K) (i : Inputs (interior A) T)
    (D : Correction L T) (z : X (interior A)) : Prop :=
  ∃ w U, Path l 1 i.x w (i.F + correction tube dom T D + i.B w) U ∧
    val (interior A) z = U T

theorem corrected_endpoint (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (l : VelocityInterpolation (interior A) K)
    (hi : Inputs.Family I) (ha : ∀ k, (I k).Admissible b N)
    (hb : 0 < b) (hy : y < b) (ht : b < T)
    (D : S → Correction L T) (hD : Continuous D) (x : ℝ) :
    ∃ Z : C(Correction L T × S,X (interior A)), ∀ e k,
      Corrected tube dom l (I k) (Cone.Passive.cut x y (D k + e)) (Z (e,k)) := by
  let E₀ := Correction L T × S
  let U := fun z : E₀ => I z.2
  have hu : Inputs.Family U := ⟨hi.initial.comp continuous_snd,hi.load.comp continuous_snd,
    hi.drift.comp continuous_snd,hi.body.comp continuous_snd⟩
  let C := fun z : E₀ => (U z).F + correction tube dom T (Cone.Passive.cut x y (D z.2 + z.1))
  have hc : Continuous C := hu.load.add ((correction tube dom T).continuous.comp
    ((Cone.Passive.cut_continuous x y).comp ((hD.comp continuous_snd).add continuous_fst)))
  refine (continuous_endpoint dom l hu (fun z => ha z.2) hc hb ht
    (fun z => correction_free (ha z.2) tube dom (D z.2 + z.1) hb.le hy x)).elim ?_
  intro Z hZ
  exact ⟨⟨Z,hZ.1⟩,fun e k => hZ.2 (e,k)⟩

theorem tolerance {E W : Type} [NormedAddCommGroup E] [NormedAddCommGroup W]
    [CompactSpace S] [T2Space S] (Z : C(E × S,W)) (hε : 0 < ε) :
    ∃ r > 0, ∀ k : S, ∀ e : E, ‖e‖ < r → ‖Z (e,k) - Z (0,k)‖ < ε := by
  obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp (Z.curry.continuous.continuousAt (x := 0)) ε hε
  refine ⟨r,hr,fun k e h => ?_⟩
  have hm := he (x := e) (by rwa [dist_zero_right])
  rw [dist_eq_norm] at hm
  exact ((Z.curry e - Z.curry 0).norm_coe_le_norm k).trans_lt hm

end SingleControl.AppendixWall
