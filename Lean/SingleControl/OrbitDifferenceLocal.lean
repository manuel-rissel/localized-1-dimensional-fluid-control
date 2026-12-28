module
public import Planar.WallEvolution.Periodic
public import Planar.WallEvolution.Stationary
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Correcting a variable source in the bounded domain -/

@[expose] public noncomputable section
namespace SingleControl.OrbitDifference
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

theorem near_diagonal {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e l : ℝ → Z} (he : Continuous e) (hl : Continuous l)
    (hp : ‖e t‖ < ε) :
    ∃ A : Set ℝ, IsOpen A ∧ t ∈ A ∧ ∀ b ∈ A, ∀ r ∈ A, ‖e r + (r-b) • l r‖ < ε := by
  let f := fun p : ℝ × ℝ => ‖e p.2 + (p.2-p.1) • l p.2‖
  have hf : Continuous f := ((he.comp continuous_snd).add
    ((continuous_snd.sub continuous_fst).smul (hl.comp continuous_snd))).norm
  have ht : f (t,t) < ε := by simpa only [f,sub_self,zero_smul,add_zero] using hp
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt (gt_mem_nhds ht))
  refine ⟨Metric.ball t d,Metric.isOpen_ball,Metric.mem_ball_self hd,?_⟩
  intro b hb r hr
  exact hs (show (b,r) ∈ Metric.ball (t,t) d by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt hb hr)

/-- A first-order correction with this single D works on every
subinterval of a neighbourhood of the specified instant. -/
theorem local_correction {t : ℝ}
    (hp : ‖defect 0 (Y.q t) (P.q t) (P.r t) + D.1‖ < ε) :
    ∃ A : Set ℝ, IsOpen A ∧ t ∈ A ∧ ∀ b ∈ A, ∀ r ∈ A,
      ‖defect 0 (Y.q r) ((remove P D b).q r) ((remove P D b).r r)‖ < ε := by
  let e := fun r => defect 0 (Y.q r) (P.q r) (P.r r) + D.1
  let l := fun r => linearized (Y.q r) D
  have hl : Continuous l :=
    (Y.cont.snd.snd.fst.clm_apply continuous_const).add (D.2.2.1.continuous.comp Y.cont.fst)
  have he : Continuous e := by
    have hm : Continuous (fun r => linearized (Y.q r) (P.q r)) :=
      (Y.cont.snd.snd.fst.clm_apply P.cont.fst).add (P.cont.snd.snd.fst.clm_apply Y.cont.fst)
    simp only [e,defect_zero]
    exact (hm.neg.sub P.slope).add continuous_const
  obtain ⟨A,ha,ht,h⟩ := near_diagonal he hl (t := t) hp
  refine ⟨A,ha,ht,fun b hb r hr => ?_⟩
  rw [remove_defect]
  exact h b hb r hr

/-- Each residual is small after adding some admissible source in E.
No continuity of the source selection is needed. -/
def Correctable (dom : Domain Ω Γ) (E : Submodule ℝ (X Ω)) (Y P : Motion Ω)
    (s S ε : ℝ) : Prop :=
  ∀ r ∈ Icc s S, P.q r ∈ valid dom ∧ ∃ D ∈ valid dom, state dom D ∈ E ∧
    ‖defect 0 (Y.q r) (P.q r) (P.r r) + D.1‖ < ε

theorem Correctable.uniform (h : Correctable dom E Y P s S ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ b c : ℝ, s ≤ b → b < c → c ≤ S → c-b ≤ d →
      ∃ D : Data Ω, state dom D ∈ E ∧ Approx dom Y b c (remove P D b) ε := by
  have hh (r : Icc s S) := (h _ r.property).2
  choose D hD he hd using hh
  choose A ha hr hp using fun r => local_correction (hd r)
  have hc : Icc s S ⊆ ⋃ r, A r := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hr ⟨x,hx⟩⟩
  obtain ⟨d,hd',hs⟩ := lebesgue_number_lemma_of_metric isCompact_Icc ha hc
  refine ⟨d/2,half_pos hd',?_⟩
  intro b c hb hbc hc' hδ
  obtain ⟨q,hq⟩ := hs b ⟨hb,hbc.le.trans hc'⟩
  refine ⟨D q,he q,?_⟩
  intro r hrc
  refine ⟨(valid dom).add_mem (h _ (Icc_subset_Icc hb hc' hrc)).1
    ((valid dom).smul_mem _ (hD q)),hp q b (hq (Metric.mem_ball_self hd')) r (hq ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hrc.1)]
  exact ((sub_le_sub_right hrc.2 b).trans hδ).trans_lt (half_lt_self hd')

end SingleControl.OrbitDifference
