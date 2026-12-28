module
public import SingleControl.ClearanceBridgeVaryLimit

/-! # One-sided clearance in either time direction for inlet fields -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Metric SingleControl.Chart Planar.ArcControl
variable {Ω Γ K : Set Plane} {c : Arcs Ω Γ} {ψ : Plane → ℝ}
  {g : Extension.Flow K ψ} {x : Plane} {s t : ℝ}

theorem preserve (dom : Domain Ω Γ) (hg : g.Z ∈ sources Ω (inlet c))
    (hs : ∀ r ∈ uIcc 0 t, g.Φ r x ∉ inlet c)
    (hx : x ∈ closure Ω) : g.Φ t x ∈ closure Ω ∧ (x ∈ Ω → g.Φ t x ∈ Ω) := by
  have hp : ∀ P : Set Plane,
      (∀ y ∈ P, ∀ b : ℝ, (∀ u, |u| ≤ |b| → g.Φ u y ∉ inlet c) → g.Φ b y ∈ P) →
      x ∈ P → g.Φ t x ∈ P := by
    intro P hP h₀
    let D := {b | g.Φ b x ∈ P}
    have hc : Continuous (fun s => g.Φ s x) := g.joint.continuous.comp
      (continuous_id.prodMk continuous_const)
    have op (r) (hr : r ∈ uIcc 0 t) : r ∈ interior D ∪ interior Dᶜ := by
      obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
        (hc.continuousAt ((Signed.inlet_closed c).isOpen_compl.mem_nhds (hs r hr)))
      by_cases h : r ∈ D
      · left
        apply mem_interior_iff_mem_nhds.mpr
        filter_upwards [ball_mem_nhds r hδ] with b hb
        have hv := hP _ h (b-r)
        rw [← g.group,sub_add_cancel] at hv
        apply hv
        intro u hu
        rw [← g.group]
        apply hd
        rw [mem_ball,Real.dist_eq,add_sub_cancel_right]
        rw [mem_ball,Real.dist_eq] at hb
        exact hu.trans_lt hb
      right
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [ball_mem_nhds r (half_pos hδ)] with b hb
      intro h'
      apply h
      have hv := hP _ h' (r-b)
      rw [← g.group,sub_add_cancel] at hv
      apply hv
      intro u hu
      rw [← g.group]
      apply hd
      rw [mem_ball,Real.dist_eq,add_sub_assoc]
      rw [mem_ball,Real.dist_eq] at hb
      rw [abs_sub_comm] at hu
      exact (abs_add_le _ _).trans_lt (by linarith only [hb,hu])
    have hz : 0 ∈ D := by simpa [D,g.identity] using h₀
    have h₁ := (op _ left_mem_uIcc).resolve_right (fun h => interior_subset h hz)
    have hi : uIcc 0 t ⊆ interior D := IsPreconnected.subset_left_of_subset_union
      isOpen_interior isOpen_interior (disjoint_compl_right.mono interior_subset interior_subset)
      op ⟨0,left_mem_uIcc,h₁⟩ isPreconnected_Icc
    change t ∈ D
    exact interior_subset (hi right_mem_uIcc)
  exact ⟨hp _ (fun _ hy _ hu => invariant g dom hg (Signed.inlet_closed c).isOpen_compl
    (Signed.disjoint c) hy hu) hx,hp _ (fun _ hy _ hu => flow_inside dom g hg
      (Signed.inlet_closed c).isOpen_compl (Signed.disjoint c) hy hu)⟩

theorem interval (hs : ∀ b ∈ Icc 0 t, g.Φ (-b) x ∉ inlet c)
    (ht : 0 ≤ t) : ∀ r ∈ uIcc 0 (-t), g.Φ r x ∉ inlet c := by
  intro r hr
  rw [uIcc_of_ge (neg_nonpos.mpr ht)] at hr
  simpa only [neg_neg] using hs (-r) ⟨neg_nonneg.mpr hr.2,neg_le.mp hr.1⟩

end SingleControl.ClearanceBridge.Vary
