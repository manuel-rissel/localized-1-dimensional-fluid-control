module
public import SingleControl.Theorems.PriorZero
public import SingleControl.Theorems.PriorPhysical

/-! # Theorem 8.1 without a common initial silence interval for the prior -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall SingleControl.TransportBridge
open SingleControl.Reversal LevelLeg
open scoped Topology ContDiff
open Vary.Common

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {Y : H Ω}
  {φ : ℝ → ℝ} {ν T L a η ε : ℝ}
  {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {B : K → ℝ → ℝ}

/-- The appended controls are continuous in the smooth topology for
compact families of durations and level coefficients. The prior only needs
joint continuity of values and individual compact support. Every data point
is tested against every field parameter. The terminal pullback is zero
outside the retained set. All complete cycles have two smooth signals
supported compactly in their respective open time slots, with the same
flux σ and −σ throughout the family. No overlap or nonvanishing is required. -/
theorem theorem_8_1_prior (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y) (hL : 0 < L)
    (P : List (A → LevelLeg p φ)) (hf : ∀ g ∈ P, LevelLeg.family g)
    (hs : ∀ i, safe (Cut.initial m.flow (closure Ω) L) (atParam P i))
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β : A → ℝ → ℝ, Vary.Timeline a T L η β ∧ SmoothPassages a T L η β ∧
      (∀ i, (∫ t in a..T, β i t) = -L ∧
        ∀ t ∈ Icc a T, (∫ s in a..t, β i s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K × A,Scalar Ω),
        (∀ k i G, ⇑(F k) =ᵐ[time T] G →
          Ends p φ ν T (X k).val G (B k) (reconstruction dom.curl_bijective (V (k,i))) ∧
          Ends p φ ν T (X k).val G (B k + β i) (reconstruction dom.curl_bijective (Z (k,i)))) ∧
        ∀ k i, (⇑(W (k,i)) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V (k,i) (follow (atParam P i) (m.flow.Φ (-L) x)))) ∧ ‖Z (k,i) - W (k,i)‖ < ε := by
  by_cases hz : φ = 0
  · subst φ
    have h : Short dom c Y 0 ((Cut.last m.flow dom.isOpen L hL.le).operator dom.isOpen) L :=
      outflow_zero hY (realization dom hY m) hL
    obtain ⟨β,hβ,V,Z,hV,hZ,he⟩ := point_viscosity_zero h hY hν ha ht (half_pos hη) hε X F hB
    have hj := idle_timeline A ht.le hη hβ
    have hj' : SmoothPassages a T L η (fun _ : A => β) :=
      ⟨η/2/2,⟨half_pos (half_pos hη),half_lt_self (half_pos hη)⟩,
        a,a,le_rfl,le_rfl,ht.le,0,β,.idle (half_pos hη) a,hβ,fun _ => (zero_add _).symm⟩
    let Q := (Cut.last m.flow dom.isOpen L hL.le).operator dom.isOpen
    refine ⟨_,hj,hj',fun i => totals (hj.valid i).toWindow ha,
      ⟨fun w => V w.1,V.continuous.comp continuous_fst⟩,
      ⟨fun w => Z w.1,Z.continuous.comp continuous_fst⟩,
      ⟨fun w => Q (V w.1),Q.continuous.comp (V.continuous.comp continuous_fst)⟩,
      fun k _ G hG => ⟨hV k G hG,hZ k G hG⟩,fun k i =>
        ⟨cut_formula dom m hL (atParam P i) (V k),he k⟩⟩
  have hn := Function.ne_iff.mp hz
  obtain ⟨β,hβ,hpass,htot,V,Z,W,hend,hpull⟩ := point_selectors hY m hL
    (lift_family dom Y hφ hn hf)
    (fun i => lift_safe dom Y hφ hn i _ P (hs i)) hν ha ht hη hε X F hB
  refine ⟨β,hβ,hpass,htot,V,Z,W,hend,fun k i => ?_⟩
  simpa only [lift_follow] using hpull k i

end SingleControl.ClearanceBridge
