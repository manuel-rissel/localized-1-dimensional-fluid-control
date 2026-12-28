module
public import SingleControl.Theorems.ZeroTraceList

/-! # Mixed transport by individually available signed traces -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.ZeroTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ α : ℝ → ℝ} {T M : ℝ}
    {l : VelocityInterpolation Ω M} {g : Signals c T}
    {w : V Ω T} {U : ℝ → H Ω}

open SingleControl.TransportBridge SingleControl.ClearanceBridge
open Vary.Common
variable {ν L a η ε : ℝ} {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {B : K → ℝ → ℝ}

/-- If the original trace vanishes, every permitted list acts as the identity
on the closed fluid. Only the prescribed cut has to be implemented. -/
theorem stationary_transport (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hL : 0 < L) (P : List (A → Leg dom p Y 0))
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β : A → ℝ → ℝ, Vary.Timeline a T L η β ∧ SmoothPassages a T L η β ∧
      (∀ i, (∫ t in a..T, β i t) = -L ∧
        ∀ t ∈ Icc a T, (∫ s in a..t, β i s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K × A,Scalar Ω),
        (∀ k i G, ⇑(F k) =ᵐ[time T] G →
          Ends p 0 ν T (X k).val G (B k) (reconstruction dom.curl_bijective (V (k,i))) ∧
          Ends p 0 ν T (X k).val G (B k + β i) (reconstruction dom.curl_bijective (Z (k,i)))) ∧
        ∀ k i, (⇑(W (k,i)) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V (k,i) (follow (atParam P i) (m.flow.Φ (-L) x)))) ∧ ‖Z (k,i) - W (k,i)‖ < ε := by
  have hz : Inlet.Trace c 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨β,hβ,hpass,htot,V,Z,W,hend,hpull⟩ := theorem_8_1_prior (A := A)
    dom hz hY m hL [] (fun _ hg => by cases hg) (fun _ => trivial) hν ha ht hη hε X F hB
  refine ⟨β,hβ,hpass,htot,V,Z,W,hend,fun k i => ⟨?_,(hpull k i).2⟩⟩
  rw [← stationary_cut hY m hL]
  exact (hpull k i).1

/-- A common finite list of arbitrary smoothly varying fields can mix
level selectors and signed movements. All estimates hold for the
Cartesian product of field and fluid data. -/
theorem mixed_transport (hφ : Inlet.Trace c φ) (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hL : 0 < L)
    (P : List (A → Leg dom p Y φ)) (hf : ∀ g ∈ P, family g)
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
    exact stationary_transport hY m hL P hν ha ht hη hε X F hB
  have hn := Function.ne_iff.mp hz
  obtain ⟨β,hβ,hpass,htot,V,Z,W,hend,hpull⟩ := point_strong hY m hL
    (lift_family hY hφ hn hf)
    (fun i => lift_safe hY hφ hn i _ P (hs i)) hν ha ht hη hε X F hB
  refine ⟨β,hβ,hpass,htot,V,Z,W,hend,fun k i => ?_⟩
  simpa only [lift_follow] using hpull k i

end SingleControl.Theorems.ZeroTrace
