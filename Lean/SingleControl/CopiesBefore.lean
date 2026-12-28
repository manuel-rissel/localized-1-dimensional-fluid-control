module
public import SingleControl.CopiesSchedule
import Mathlib.Tactic.Linarith

/-! # A physical control for a weighted motion followed by a fixed truncation -/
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

open SingleControl.Chart
variable {H H' C E : Set Plane} {u v : Plane → ℝ}
  {A : Extension.Flow H u} {B : Extension.Flow H' v}
  {G' J' : ℝ → RunLeg Ω} {S : ℝ} {l r : Cut.Passage Ω}

theorem PairReady.before (h : PairReady A B G' J' E)
    (dom : Domain Ω Γ) (hz : B.Z ∈ sources Ω E)
    (he : IsClosed E) (hwall : E ⊆ frontier Ω) (hne : E.Nonempty) (hc : IsCompact C)
    (hp : ∀ t ∈ Icc (0:ℝ) S, ∀ x ∈ C, B.Φ (-t) x ∉ E)
    (hS : 0 < S) (hw : r.active = l.active)
    (hback : EqOn r.back (B.Φ (-S) ∘ l.back) l.active)
    (hstay : MapsTo l.back l.active C)
    (hg : ∀ σ > 0, CopiesLeg dom c Y φ (G' σ) σ (σ+σ))
    (hj : ∀ σ > 0, CopiesLeg dom c Y φ (J' σ) (-σ) (σ+σ)) :
    Before dom c Y φ (l.operator dom.isOpen) (r.operator dom.isOpen) := by
  intro T a d η ε ha hd ht hη hε K _ _ _ X F
  have hX := isCompact_range X.continuous
  obtain ⟨N,hN⟩ := hX.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨n,hs,hs',ds,_,hv,hend,hz'⟩ := (h.backward dom hz he hwall hne hc hp hS
    (isCompact_range F.continuous) ha.le (lt_add_of_pos_right _ hd) ht hX
    (half_pos hε) (show 0 < η/4 by linarith) hw hback hstay N).exists
  obtain ⟨α,hα,W,hW⟩ := copy_schedule (hg _ hs) (hj _ hs) (by linarith) hη ha.le
    hv (hend.le.trans ht) X F (half_pos hε)
  refine ⟨Ends a ds - a,⟨sub_nonneg.mpr (hv.bounds a),by linarith⟩,α,?_,W,?_⟩
  · rwa [add_sub_cancel]
  intro k
  rw [add_sub_cancel]
  obtain ⟨hact,z,hz₀,hz₁⟩ := hW k
  have hb := (hz' _ (mem_range_self k) _ (hN _ (mem_range_self k))).2 z hz₀
    _ (mem_range_self k)
  rw [id_eq,sub_self,norm_zero,zero_add] at hb
  have hd' : ‖l.operator dom.isOpen (W k) - l.operator dom.isOpen z‖ < ε/2 := by
    rw [← map_sub]
    exact (l.norm_act dom.isOpen _).trans_lt hz₁
  exact ⟨hact,(norm_sub_le_norm_sub_add_norm_sub _ (l.operator dom.isOpen z) _).trans_lt
    ((add_lt_add hd' hb).trans_eq (add_halves ε))⟩

end SingleControl.Reversal
