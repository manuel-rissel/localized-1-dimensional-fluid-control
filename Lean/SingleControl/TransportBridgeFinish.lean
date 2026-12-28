module
public import SingleControl.TransportBridgeWindow

/-! # Terminal updates with free evolution on both sides -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable {Q : Scalar Ω →L[ℝ] Scalar Ω} [CompactSpace K] [T2Space K]

/-- The start time may be chosen after fixing the allowable displacement
of the initial values. This places the comparison at the prescribed time. -/
theorem Short.finish (h : Short dom c Y φ Q L)
    (hb : 0 < b) (ht : b ≤ T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) :
    ∃ γ > 0, ∃ δ > 0, ∀ a ∈ Ioo (max 0 (b-δ)) b,
      ∀ W : C(K,Scalar Ω), (∀ k, ‖W k-X k‖ < γ) →
    ∃ β, Window a b L η β ∧ ∃ Z : C(K,Scalar Ω), ∀ k,
      Acts dom c Y φ a b (F k) β (recover dom (W k)) (Z k) ∧ ‖Z k-Q (X k)‖ < ε := by
  obtain ⟨ρ,hρ,δ,hδ,hu⟩ := Mesh.end_tolerance dom hb ht he
    (⟨fun k => Q (X k),Q.continuous.comp X.continuous⟩ : C(K,Scalar Ω)) F
  obtain ⟨γ,hγ,hγ'⟩ := Metric.uniformContinuous_iff.mp Q.uniformContinuous (ρ/2) (half_pos hρ)
  refine ⟨γ,hγ,δ,hδ,?_⟩
  rintro a ⟨ha',hab⟩ W hW
  obtain ⟨ha,hδ'⟩ := max_lt_iff.mp ha'
  obtain ⟨r,hr,β,hβ,V,hV⟩ := h ha (sub_pos.mpr hab)
    (show a+(b-a) ≤ T by linarith) hη (half_pos hρ) W F
  have hj : a+r < b := by linarith [hr.2]
  have hr' : a ≤ a+r := by linarith [hr.1]
  obtain ⟨Z,hZ⟩ := Mesh.coast dom (ha.le.trans hr') hj ht V F
  refine ⟨β,hβ.coast ha.le hr' hj.le,Z,?_⟩
  intro k
  have hc := free_acts dom c Y φ (F := F k) (a := a+r) (sub_pos.mpr hj) (hZ k)
  rw [add_sub_cancel] at hc
  refine ⟨by simpa using Acts.join hβ.piece (Mesh.empty_piece (a+r) b) hr' hj.le (hV k).1 hc,?_⟩
  have hq := hγ' (show dist (W k) (X k) < γ by rw [dist_eq_norm]; exact hW k)
  rw [dist_eq_norm] at hq
  have hv : ‖V k-Q (X k)‖ < ρ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Q (W k)) _).trans_lt
      ((add_lt_add (hV k).2 hq).trans_eq (add_halves _))
  apply hu (b-(a+r)) ⟨sub_pos.mpr hj,by linarith⟩ k _ hv
  rw [sub_sub_cancel]
  exact hZ k

end SingleControl.TransportBridge
