module
public import SingleControl.MeshRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical implementation of a full interval followed by a jump -/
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

variable [CompactSpace K] [T2Space K] [CompactSpace L] [T2Space L]

/-- The physical controls are indexed only by the wall parameter. The
accuracy of the terminal motion is uniform over all independent data. -/
theorem Slot.impulse (h : Slot p φ I A G D) (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) (hi : a ∉ I) (hj : b ∉ I)
    (hη : 0 < η) (hε : 0 < ε) (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T))
    (hk : Kick dom c Y φ Q w e) :
    ∃ B, Budget a b A B w (e+η) ∧ ∃ Z : C(K × L,Scalar Ω), ∀ k y,
      Acts dom c Y φ a b (F k) (B y) (X k) (Z (k,y)) ∧
      ∀ q, ReadsPart dom Y a b (X k) (F k) (A y) ((G+D) y) q → ‖Z (k,y)-Q q‖ < ε := by
  obtain ⟨γ,hγ,hQ⟩ := Metric.uniformContinuous_iff.mp Q.uniformContinuous (ε/2) (half_pos hε)
  obtain ⟨B,hB,Z,hZ⟩ := h.physical dom hY hφ hne ha hab ht hi hj (half_pos hη) hγ X F
  have hp : Supported a b B := hB.program
  obtain ⟨s,hs,hc⟩ := hp.shorten ha hab
  obtain ⟨V,hV⟩ := hc.response dom hY hφ ha hs.1 (hs.2.le.trans ht) X F
  have hs' := ha.trans hs.1.le
  let F' := F.comp (ContinuousMap.fst : C(K × L,K))
  obtain ⟨β,hβ,R,W,hR⟩ := hk.gap hs' hs.2 ht (half_pos hη) (half_pos hε) V F'
  have hβ' := uniform_piece (L := L) hβ hs'
  have hh := hB.augment hc hβ ha hs.1.le hs.2.le
  rw [show η/2+(e+η/2) = e+η by ring] at hh
  refine ⟨_,hh,R,?_⟩
  intro k y
  obtain ⟨hw,hr,hr'⟩ := hR (k,y)
  refine ⟨hc.chain hβ' hs.1.le hs.2.le (hV k y) hr,?_⟩
  intro q hq
  have hg := free_acts dom c Y φ (a := s) (F := F k) (sub_pos.mpr hs.2) hw
  rw [add_sub_cancel] at hg
  have hv : Acts dom c Y φ a b (F k) (B y) (X k) (W (k,y)) := by
    obtain ⟨_,_,hp'⟩ := hc.piece y
    simpa using Acts.join hp' (empty_piece s b) hs.1.le hs.2.le (hV k y) hg
  have heq := acts_equal hY hφ ha hab ht (hc.smooth y).continuous hv (hZ k y).1
  rw [heq] at hr'
  have hq' := hQ (show dist (Z (k,y)) q < γ by rw [dist_eq_norm]; exact (hZ k y).2 q hq)
  rw [dist_eq_norm] at hq'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hr' hq').trans_eq (add_halves _))

end SingleControl.Mesh
