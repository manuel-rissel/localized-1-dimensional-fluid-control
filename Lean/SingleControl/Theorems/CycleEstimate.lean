module
public import SingleControl.Theorems.CycleTrack

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform endpoint stability through the common free tail -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open SingleControl.Reversal SingleControl.Pulse SingleControl.TransportBridge
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {a b d e t T κ δ σ w η ε L ν : ℝ} {A : Type} [TopologicalSpace A]
  {C D : A → ℝ → ℝ} {α β χ : ℝ → ℝ}

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ : ℝ → ℝ} {K : Type} [TopologicalSpace K] {B D' : K → ℝ → ℝ}


variable {M : ℝ} {l : VelocityInterpolation Ω M}
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} [CompactSpace K]

theorem Track.reference (q : Track dom c Y φ l b X F B) :
    ∃ R : ℝ, ∀ k, ‖(X k).val‖ ≤ R ∧ ‖F k‖ ≤ R ∧
      ‖wallSignal dom c T (q.trace k)‖ ≤ R := by
  have hs : Continuous (fun k => wallSignal dom c T (q.trace k)) :=
    (wallSignal dom c T).continuous.comp q.trace.continuous
  let U : C(K,Lp (H1 Ω) 2 (time T)) := ⟨_,hs⟩
  refine ⟨max (max ‖X‖ ‖F‖) ‖U‖,fun k => ?_⟩
  exact ⟨(X.norm_coe_le_norm k).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (F.norm_coe_le_norm k).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (U.norm_coe_le_norm k).trans (le_max_right _ _)⟩

theorem remove_zero {u v r s x y N : ℝ} (hv : 0 ≤ v)
    (hr : r = 0) (hs : s = 0)
    (h : u + v ≤ N*(r+s+x+y)) : u ≤ N*(x+y) := by
  rw [hr,hs,zero_add,zero_add] at h
  exact (le_add_of_nonneg_right hv).trans h

theorem zero_gap {E : Type} [NormedAddCommGroup E] (x : E) : ‖x-x‖ = 0 := by
  rw [sub_self,norm_zero]

theorem solution_estimate (dom : Domain Ω Γ) (hb : b ∈ Ico 0 T)
    (l : VelocityInterpolation Ω M) (P R : ℝ) (hP : 0 ≤ P) :
    ∃ N > 0, ∀ {x : H Ω} {Z Z' : ℝ → H Ω} {f : Drive Ω T}
      {g g' : Lp (H1 Ω) 2 (time T)} {w v : V Ω T} {U W : ℝ → H Ω}
      {d : Lp ℝ 2 (time T)}, Cone.Rough.Solution l 1 x Z f g w U →
      Cone.Rough.Solution l 1 x Z' f g' v W → Velocity T P Z → Velocity T P Z' →
      VelocityDistance Z Z' d → ‖x‖ ≤ R → ‖f‖ ≤ R → ‖g'‖ ≤ R →
      ‖U b-W b‖ ≤ N * (‖g-g'‖ + ‖d‖) := by
  refine (data_stability dom zero_lt_one (hb.1.trans hb.2.le) l P R hP).elim ?_
  intro N hn
  refine ⟨N,hn.1,?_⟩
  intro x Z Z' f g g' w v U W d hu hw hz hz' hd hx hf hg
  have h := hn.2 hu hw hz hz' hd hx hf hg b ⟨hb.1,hb.2.le⟩
  exact remove_zero (norm_nonneg (w-v)) (zero_gap x) (zero_gap f) h

theorem Track.estimate (q : Track dom c Y φ l b X F B) (hY : ProfileLift p Y)
    (hb : b ∈ Ico 0 T) (hB : SignalsOn 0 T B) :
    ∃ N > 0, ∀ {D : K → ℝ → ℝ} (w : Track dom c Y φ l b X F D),
      SignalsOn 0 T D → (∀ k t, |D k t| ≤ |B k t|) →
      ∀ k (d : Lp ℝ 2 (time T)),
        VelocityDistance (fun t => D k t • Y) (fun t => B k t • Y) d →
        ‖(w.value k).val - (q.value k).val‖ ≤
          N*(wall_difference dom c T (w.trace k) (q.trace k) + ‖d‖) := by
  refine q.reference.elim ?_
  intro R hR
  obtain ⟨V,hV,hv⟩ := bounded_drift dom hY hB
  refine (solution_estimate dom hb l V R hV).elim ?_
  intro N hn
  refine ⟨N,hn.1,?_⟩
  intro D w hD hd k d hdist
  rw [← w.reads,← q.reads]
  exact hn.2 (w.solves k) (q.solves k)
    (hv k _ (hD.smooth k).continuous (hd k))
    (hv k _ (hB.smooth k).continuous (fun _ => le_rfl)) hdist
    (hR k).1 (hR k).2.1 (hR k).2.2

theorem Track.modulus (q : Track dom c Y φ l b X F B) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hb : b ∈ Ico 0 T) (hB : SignalsOn 0 T B) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {D : K → ℝ → ℝ} (w : Track dom c Y φ l b X F D),
      SignalsOn 0 T D → (∀ k t, |D k t| ≤ |B k t|) →
      (∀ k, (∫ t, (D k t - B k t)^2 ∂time T) < ρ^2) →
      ∀ k, dist (q.value k) (w.value k) < ε := by
  obtain ⟨L,hL,h⟩ := q.estimate hY hb hB
  obtain ⟨N,hN,hn⟩ := input_modulus dom hY hφ T
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (show 0 < ε/(L*N) by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro D w hD hd hdiff k
  obtain ⟨d,hdist,hb'⟩ := hn _ _ _ _ (hD.smooth k).continuous (hB.smooth k).continuous
    (w.sample k) (q.sample k) ρ hρ (hdiff k)
  rw [dist_comm,Subtype.dist_eq,dist_eq_norm]
  refine (h w hD hd k d hdist).trans_lt ((mul_le_mul_of_nonneg_left hb' hL.le).trans_lt ?_)
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ (mul_pos hL hN)).mp hρ'

end SingleControl.ClearanceBridge.Vary.Common
