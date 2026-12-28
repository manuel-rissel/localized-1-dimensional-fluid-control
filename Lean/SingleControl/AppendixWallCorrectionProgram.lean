module
public import SingleControl.AppendixWallCorrection

/-! # Finite programs for arbitrary square-integrable full-wall corrections -/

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

variable {e : Fin m → Calibration.Wall L} {V₀ : P → Correction L T}

structure SumProgram (B : Program P m) (Q φ : ℝ → ℝ) (e : Fin m → Calibration.Wall L)
    (V₀ : P → Correction L T) : Prop where
  generated : ∀ j, ⇑(e j) =ᵐ[volume.restrict (Ico (0:ℝ) L)]
    fun s => B.base.A j * φ s * (B.base.valid j).M (B.base.A j * Q s)
  joint : ∀ j, Continuous (fun z : P × ℝ => B.g z.1 j z.2)
  cont : Continuous V₀
  values : ∀ p, ⇑(V₀ p) =ᵐ[time T] fun t => ∑ j, B.g p j t • e j

def InCone (Q φ : ℝ → ℝ) (D : P → Correction L T) : Prop :=
  ∀ p, ∀ᵐ t ∂time T, D p t ∈ closure (Cone.ClosedCone.sums
    (pulseDirections (volume.restrict (Ico (0:ℝ) L)) Q φ))

theorem InCone.approximate [CompactSpace P] [T2Space P] {D : P → Correction L T}
    (h : InCone Q φ D) (hc : Continuous D) (hε : 0 < ε) :
    ∃ (m : ℕ) (B : Program P m) (e : Fin m → Calibration.Wall L) (V₀ : P → Correction L T),
      SumProgram B Q φ e V₀ ∧ ∀ k, ‖V₀ k - D k‖ < ε := by
  unfold InCone at h
  simp only [closure_eq] at h
  obtain ⟨m,P,e,_,V,_,he,_,_,_,_,hj,hV,hd,hv⟩ :=
    Cone.program hc h isOpen_univ (Eventually.of_forall fun _ => mem_univ _) hε
  exact ⟨m,P,e,V,⟨he,fun j => by simpa only [iteratedDeriv_zero] using hj j 0,hV,hv⟩,
    fun k => by rw [norm_sub_rev]; exact hd k⟩

theorem SumProgram.wall (h : SumProgram B Q φ e V₀)
    (tube : Tube f A E δ) (dom : Domain (interior A) Γ) {Y : Plane → Plane}
    (hY : f.flux Y = Q) (p : P) (j : Fin m) :
    WallFunctional tube Y (B.data p) (fun _ => φ) j (Calibration.wallLoad tube dom (e j)) := by
  intro ξ hξ hw
  rw [Calibration.wallLoad_test tube dom (e j) hξ hw]
  apply integral_congr_ae
  filter_upwards [h.generated j] with t ht
  rw [ht,direction,hY,mul_comm]
  rfl

theorem SumProgram.effective (h : SumProgram B Q φ e V₀)
    (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (x y : ℝ) (p : P) :
    Effective (B.data p) (fun j => Calibration.wallLoad tube dom (e j)) x y
      (correction tube dom T (Cone.Passive.cut x y (V₀ p))) := by
  filter_upwards [h.values p,Cone.Passive.cut_ae x y (V₀ p),
    correction_ae tube dom (Cone.Passive.cut x y (V₀ p))] with t hv hc he
  intro z
  rw [he,hc,Pulse.Cartesian.wallLoad]
  by_cases ht : t ∈ Ioc x y
  · rw [indicator_of_mem ht,indicator_of_mem ht,hv,map_sum]
    simp only [map_smul,Program.data]
  · rw [indicator_of_notMem ht,indicator_of_notMem ht,map_zero]

end SingleControl.AppendixWall
