module
public import SingleControl.GenerateFields
import Mathlib.Tactic.Ring

/-! # Clearance from the wall patch implies preservation of the fluid region -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Bracket
open Set Filter Metric
open scoped Topology ContDiff

variable {Ω Γ U E K : Set Plane} {ψ : Plane → ℝ}
    (g : Extension.Flow K ψ) (s : Switched.Stream) {x : Plane} {t : ℝ}

theorem conserved (he : EqOn g.Z (Extension.field s.ψ) (closure Ω)) {b : ℝ}
    (hx : g.Φ b x ∈ closure Ω) :
    HasDerivAt (fun r => s.ψ (g.Φ r x)) 0 b := by
  have h := (s.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt b (g.curve x b)
  have hz : fderiv ℝ s.ψ (g.Φ b x) (g.Z (g.Φ b x)) = 0 := by
    rw [Hamilton.linear _ (g.Z (g.Φ b x)),he hx]
    simp [Extension.field]
    ring
  rwa [hz] at h

theorem stay_nonzero (dom : Domain Ω Γ)
    (he : EqOn g.Z (Extension.field s.ψ) (closure Ω))
    (hw : ∀ z ∈ frontier Ω, z ∈ U → s.ψ z = 0)
    (hx : x ∈ Ω) (hn : s.ψ x ≠ 0)
    (hs : ∀ b : ℝ, |b| ≤ |t| → g.Φ b x ∈ U) : g.Φ t x ∈ closure Ω := by
  let J := Icc (-|t|) |t|
  let D := {r | g.Φ r x ∈ closure Ω ∧ s.ψ (g.Φ r x) = s.ψ x}
  have hc : Continuous (fun r => g.Φ r x) := g.joint.continuous.comp (continuous_id.prodMk continuous_const)
  have hd : IsClosed D := (isClosed_closure.preimage hc).inter
    (isClosed_eq (s.smooth.continuous.comp hc) continuous_const)
  have hint (r : ℝ) (hr : r ∈ J) (hy : r ∈ D) : r ∈ interior D := by
    have ho : g.Φ r x ∈ Ω := by
      by_contra hh
      exact hn (hy.2.symm.trans (hw _ ⟨hy.1,fun h => hh (interior_subset h)⟩
        (hs _ (abs_le.mpr hr))))
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (dom.isOpen.mem_nhds ho))
    have hball (u : ℝ) (hu : u ∈ ball r δ) : g.Φ u x ∈ closure Ω :=
      subset_closure (hb hu)
    have hm (u : ℝ) (hu : u ∈ ball r δ) := conserved g s he (hball u hu)
    obtain ⟨c,hc'⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball r δ).isPreconnected
      (fun u hu => (hm u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hm u hu).deriv)
    rw [mem_interior_iff_mem_nhds]
    exact mem_of_superset (ball_mem_nhds r hδ) fun u hu =>
      ⟨hball u hu,(hc' u hu).trans ((hc' r (mem_ball_self hδ)).symm.trans hy.2)⟩
  have h0 : (0:ℝ) ∈ J := abs_le.mp (by simp)
  have hi : (0:ℝ) ∈ D := by simp [D,g.identity,subset_closure hx]
  have hj : J ⊆ interior D := IsPreconnected.subset_left_of_subset_union
    isOpen_interior hd.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    (fun r hr => or_iff_not_imp_right.mpr fun hn' => hint r hr (not_not.mp hn'))
    ⟨0,h0,hint 0 h0 hi⟩ isPreconnected_Icc
  exact (show t ∈ D from interior_subset (hj (abs_le.mp le_rfl))).1

end SingleControl.Chart
