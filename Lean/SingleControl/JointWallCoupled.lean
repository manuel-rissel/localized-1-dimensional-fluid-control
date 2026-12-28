module
public import SingleControl.JointWallFamily

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Continuous response of the single-amplitude control family -/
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


variable {J : Set ℝ} {L : Type} [TopologicalSpace L] {B : L → ℝ → ℝ}


theorem coupled_response (dom : Domain Ω Γ) (hY : ProfileLift m Y)
    (hφ : Inlet.Trace c φ) [CompactSpace K] [CompactSpace L]
    (hd : 0 < d) (hB : Cone.Background d d J B)
    (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω d)) :
    ∃ G : C(L,Signals c d), (∀ y, JointTrace c φ (B y) (G y)) ∧
      ∃ Z : C(K × L,Scalar Ω), ∀ k y, Reads dom Y (X k) (f k) (B y) (G y) (Z (k,y)) := by
  have hc : Continuous (fun i : L × ℝ => B i.1 i.2) := by
    simpa only [iteratedDeriv_zero] using hB.joint 0
  obtain ⟨G,hG⟩ := traces hφ hc d
  obtain ⟨b,hb,hoff⟩ := background_free hd hB
  have ha : Continuous (fun i : (K × L) × ℝ => B i.1.2 i.2) :=
    hc.comp (continuous_fst.snd.prodMk continuous_snd)
  obtain ⟨Z,hZ⟩ := response (A := fun i : K × L => B i.2) dom hY ha
    ⟨fun i => X i.1,X.continuous.comp continuous_fst⟩
    ⟨fun i => f i.1,f.continuous.comp continuous_fst⟩
    ⟨fun i => G i.2,G.continuous.comp continuous_snd⟩
    hb.1 hb.2 (fun i => idle_trace hb.1 (hG i.2) (hoff i.2))
  exact ⟨G,hG,Z,fun k y => hZ (k,y)⟩

theorem actual_response (dom : Domain Ω Γ) (hY : ProfileLift m Y)
    (hφ : Inlet.Trace c φ) [CompactSpace K] [CompactSpace L]
    (hd : 0 < d) (hB : Cone.Background d d J B)
    (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω d)) (F : C(K,Drive Ω T))
    (hf : ∀ k, ⇑(f k) =ᵐ[time d] fun t => F k (a+t)) :
    ∃ G : C(L,Signals c d), (∀ y, JointTrace c φ (B y) (G y)) ∧
      ∃ Z : C(K × L,Scalar Ω), ∀ k y,
        Reads dom Y (X k) (f k) (B y) (G y) (Z (k,y)) ∧
        Acts dom c Y φ a (a+d) (F k) (delay a (B y)) (X k) (Z (k,y)) := by
  obtain ⟨G,hG,Z,hZ⟩ := coupled_response dom hY hφ hd hB X f
  exact ⟨G,hG,Z,fun k y => ⟨hZ k y,(hZ k y).acts hY (hB.valid y).smooth.continuous
    hd (hG y) (hf k) (fun _ => by rw [delay,add_sub_cancel_left])⟩⟩

end SingleControl.JointWall
