module
public import SingleControl.CopiesPair

/-! # Approximation of the full effective schedule by admissible controls -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {U : C(K,Scalar Ω)} {ds : List (ℝ × ℝ)}

theorem play_list (hg : CopiesLeg dom c Y φ G w e) (hj : CopiesLeg dom c Y φ J (-w) e)
    (he : e+e < η) (ha : 0 ≤ a) (hab : a ≤ b)
    (hv : Valid ds) (ht : Ends b ds ≤ T)
    (hx : U ∈ closure (Reached dom c Y φ a b η F X)) :
    ∃ Z : C(K,Scalar Ω), (∀ k, Played G J (F k) b (U k) ds (Z k)) ∧
      Z ∈ closure (Reached dom c Y φ a (Ends b ds) η F X) := by
  induction ds generalizing b U with
  | nil => exact ⟨U,fun _ => rfl,hx⟩
  | cons p ds ih =>
    obtain ⟨r,s⟩ := p
    obtain ⟨hr,hs⟩ := hv (r,s) List.mem_cons_self
    have hv' : Valid ds := fun p hp => hv p (List.mem_cons_of_mem _ hp)
    obtain ⟨V,W,hV,hW,hW'⟩ := play_pair hg hj he ha hab hr hs
      ((hv'.bounds _).trans ht) hx
    obtain ⟨Z,hZ,hZ'⟩ := ih (hab.trans ((le_add_of_nonneg_right hr.le).trans
      (le_add_of_nonneg_right hs.le))) hv' ht hW'
    exact ⟨Z,fun k => ⟨_,_,hV k,hW k,hZ k⟩,hZ'⟩

theorem copy_schedule (hg : CopiesLeg dom c Y φ G w e) (hj : CopiesLeg dom c Y φ J (-w) e)
    (he : e+e < η) (hη : 0 < η) (ha : 0 ≤ a) (hv : Valid ds) (ht : Ends a ds ≤ T)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) (hε : 0 < ε) :
    ∃ α, Admissible (Ends a ds) a η α ∧ ∃ W : C(K,Scalar Ω), ∀ k,
      Acts dom c Y φ a (Ends a ds) (F k) α (recover dom (X k)) (W k) ∧
      ∃ z, Played G J (F k) a (X k) ds z ∧ ‖W k - z‖ < ε := by
  have hx : X ∈ Reached dom c Y φ a a η F X :=
    ⟨0,(silent Unit hη a _).valid (),fun _ _ _ hx => hx⟩
  obtain ⟨Z,hZ,hZ'⟩ := play_list hg hj he ha le_rfl hv ht (subset_closure hx)
  obtain ⟨W,⟨α,hα,hW⟩,hW'⟩ := Metric.mem_closure_iff.mp hZ' ε hε
  refine ⟨α,hα,W,fun k => ⟨hW k,Z k,hZ k,?_⟩⟩
  rw [← dist_eq_norm,dist_comm]
  exact (ContinuousMap.dist_apply_le_dist k).trans_lt hW'

end SingleControl.Reversal
