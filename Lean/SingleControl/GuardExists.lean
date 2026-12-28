module
public import SingleControl.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Common lower bounds on distance from the inlet and the wall -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}


variable {H : Set Plane}

theorem guard_exists (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hw : E ⊆ frontier Ω) (hne : E.Nonempty)
    (hc : IsCompact C) (hh : IsClosed H) (hi : H ⊆ Ω)
    (hp : ∀ t ∈ Icc (0:ℝ) T, ∀ x ∈ C, Z.Φ t x ∉ E) :
    ∃ R : ℝ, ∃ U : Set Plane, IsOpen U ∧ E ⊆ U ∧
      ∃ r > 0, ∃ d > 0, Guard Y Z Ω (frontier Ω ∩ U) C H T R r d := by
  obtain ⟨r,hr,B,hB,hb,hs⟩ := enlarge_orbit Y Z dom hz he hc hh hi hp
  have hm : Continuous (orbit Y Z) := Y.joint.continuous.comp
    (continuous_fst.prodMk (Z.joint.continuous.comp continuous_snd))
  obtain ⟨R,hR⟩ := (dom.bounded.union (hB.image hm).isBounded).subset_closedBall (0:Plane)
  obtain ⟨a,ha,ha'⟩ := (hB.image hm).exists_thickening_subset_open he.isOpen_compl
    (image_subset_iff.mpr fun _ h => (hs _ h).1)
  let F := B ∩ (fun p : ℝ × ℝ × Plane => p.2.2) ⁻¹' H
  have hF : IsCompact F := hB.inter_right (hh.preimage continuous_snd.snd)
  obtain ⟨b,hb',hb''⟩ := (hF.image hm).exists_thickening_subset_open dom.isOpen
    (image_subset_iff.mpr fun _ h => (hs _ h.1).2 h.2)
  have hU : E ⊆ thickening (a/2) E :=
    fun x hx => mem_thickening_iff.mpr ⟨x,hx,by simpa using half_pos ha⟩
  refine ⟨R,thickening (a/2) E,isOpen_thickening,hU,r,hr,min (a/4) b,by positivity,
    (fun x hx => hR (Or.inl hx)),?_⟩
  intro t ht x hx s hs'
  have hm' := hb _ ht _ hx _ hs'
  let p := (s,t,x)
  have hp' : orbit Y Z p ∈ orbit Y Z '' B := mem_image_of_mem _ hm'
  refine ⟨hR (Or.inr hp'),?_,?_⟩
  · apply (le_infDist (hne.mono (subset_inter hw hU))).mpr
    intro y hy
    obtain ⟨w,hw',hy'⟩ := mem_thickening_iff.mp hy.2
    have h : a ≤ dist w (orbit Y Z p) := le_of_not_gt fun h =>
      ha' (mem_thickening_iff.mpr ⟨_,hp',h⟩) hw'
    change _ ≤ dist (orbit Y Z p) y
    have h' := h.trans (dist_triangle _ y _)
    rw [dist_comm w y,dist_comm y (orbit Y Z p)] at h'
    linarith only [h',hy',min_le_left (a/4) b]
  · intro hH y hy
    apply (min_le_right (a/4) b).trans
    apply le_of_not_gt
    intro h
    have hF' : orbit Y Z p ∈ orbit Y Z '' F := mem_image_of_mem _ (show p ∈ F from ⟨hm',hH⟩)
    have hyΩ : y ∈ Ω := hb'' (mem_thickening_iff.mpr ⟨_,hF',h⟩)
    exact hy.2 (dom.isOpen.interior_eq.symm ▸ hyΩ)

end SingleControl.Reversal
