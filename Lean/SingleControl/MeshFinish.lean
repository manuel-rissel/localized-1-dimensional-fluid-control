module
public import SingleControl.MeshCoast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Executing an impulse at the end of a free interval -/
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

variable [CompactSpace K] [T2Space K]

theorem Kick.finish (h : Kick dom c Y φ Q w e)
    (hb : 0 < b) (ht : b ≤ T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) :
    ∃ γ > 0, ∃ δ > 0, ∀ a ∈ Ioo (max 0 (b-δ)) b,
      ∀ W : C(K,Scalar Ω), (∀ k, ‖W k-X k‖ < γ) →
    ∃ β, Piece a b w (e+η) β ∧ ∃ Z : C(K,Scalar Ω), ∀ k,
      Acts dom c Y φ a b (F k) β (recover dom (W k)) (Z k) ∧ ‖Z k-Q (X k)‖ < ε := by
  obtain ⟨ρ,hρ,δ,hδ,hu⟩ := end_tolerance dom hb ht he
    (⟨fun k => Q (X k),Q.continuous.comp X.continuous⟩ : C(K,Scalar Ω)) F
  obtain ⟨γ,hγ,hγ'⟩ := Metric.uniformContinuous_iff.mp Q.uniformContinuous (ρ/2) (half_pos hρ)
  refine ⟨γ,hγ,δ,hδ,?_⟩
  rintro a ⟨ha',hab⟩ W hW
  obtain ⟨ha,hδ'⟩ := max_lt_iff.mp ha'
  obtain ⟨r,hr,β,hβ,V,hV⟩ := h ha.le (sub_pos.mpr hab)
    (show a+(b-a) ≤ T by linarith) hη (half_pos hρ) W F
  have hj : a+r < b := by linarith [hr.2]
  have hr' : a ≤ a+r := by linarith [hr.1]
  obtain ⟨Z,hZ⟩ := coast dom (ha.le.trans hr') hj ht V F
  refine ⟨β,?_,Z,?_⟩
  · simpa using hβ.add (empty_piece (a+r) b) ha.le hr' hj.le
  intro k
  have hc := free_acts dom c Y φ (F := F k) (a := a+r) (sub_pos.mpr hj) (hZ k)
  rw [add_sub_cancel] at hc
  refine ⟨by simpa using Acts.join hβ (empty_piece (a+r) b) hr' hj.le (hV k).1 hc,?_⟩
  have hq := hγ' (show dist (W k) (X k) < γ by rw [dist_eq_norm]; exact hW k)
  rw [dist_eq_norm] at hq
  have hv : ‖V k-Q (X k)‖ < ρ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Q (W k)) _).trans_lt
      ((add_lt_add (hV k).2 hq).trans_eq (add_halves _))
  apply hu (b-(a+r)) ⟨sub_pos.mpr hj,by linarith⟩ k _ hv
  rw [sub_sub_cancel]
  exact hZ k

end SingleControl.Mesh
