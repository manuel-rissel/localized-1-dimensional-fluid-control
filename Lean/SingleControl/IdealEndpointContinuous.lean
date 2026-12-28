module
public import SingleControl.IdealEndpointWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A continuous auxiliary endpoint family in the strong velocity norm -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {L : E →ₗ[ℝ] Scalar Ω} {dom : Domain Ω Γ}


theorem Plan.last_continuous (u : Plan dom ψ P W L a η ε) :
    ∃ Z : C(Data Ω T, Scalar Ω), ∀ p v, u.last p 0 v (Z (v,p.2)) := by
  have hb : 0 ≤ u.b := (u.aux.pre.start.trans u.time.1).le
  have ht := sub_pos.mpr u.time.2
  have hs : u.b + ((0:ℝ) + (T-u.b)) ≤ T := by rw [zero_add,add_sub_cancel]
  obtain ⟨Z,hZ⟩ := shifted_continuous dom zero_lt_one ht hb le_rfl hs
  exact ⟨Z,fun p v => by simpa only [Plan.last,sub_zero] using hZ (v,p.2)⟩

/-- Simultaneous strong approximation, continuous in data and target.
The map is assembled from the genuine free intervals and auxiliary
vorticity equation. The Hamiltonian rearrangements are instantaneous. -/
theorem Plan.continuous_endpoint (u : Plan dom ψ P W L a η ε) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ U : C(P × W,X Ω), ∀ i, u.ideal i.1.val i.2.val (U i) ∧
      ‖U i - reconstruction dom.curl_bijective (L i.2.val)‖ < ε := by
  obtain ⟨Z,hZ⟩ := u.aux.pre.continuous
  obtain ⟨K,hK⟩ := u.last_continuous
  choose z hz he using fun i : P × W =>
    u.robust i.1.property i.2.property (Preparation.exact_ends (hZ _))
  have hc : Continuous fun i => z i (u.r^2) :=
    u.wall_continuous hψ continuous_fst.subtype_val continuous_snd.subtype_val
      (Z.continuous.comp continuous_fst.subtype_val) hz
  let q (i : P × W) := K (u.update (z i (u.r^2)),i.1.val.2)
  have hq : Continuous q := K.continuous.comp ((u.update_continuous.comp hc).prodMk
    continuous_fst.subtype_val.snd)
  refine ⟨⟨fun i => reconstruction dom.curl_bijective (q i),
    (reconstruction dom.curl_bijective).continuous.comp hq⟩,?_⟩
  intro i
  have ht := hK i.1.val (u.update (z i (u.r^2)))
  exact ⟨⟨_,hZ _,_,hz i,_,ht,rfl⟩,
    (he i (z i (u.r^2)) (by simpa using u.aux.tolerance.le) (u.update (z i (u.r^2)))
      (by simpa using half_pos u.margin.1) 0 ⟨le_rfl,u.margin.1⟩).2 _ ht⟩

theorem TestPlan.continuous_endpoint {W : Set (TestSpace Ω)}
    (u : TestPlan dom ψ P W b η ε) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ U : C(P × W,X Ω), ∀ i, u.run.ideal i.1.val (u.lift i.2) (U i) ∧
      ‖U i - Wall.testVelocity dom i.2.val‖ < ε := by
  obtain ⟨U,hU⟩ := u.run.continuous_endpoint hψ
  let R (i : P × W) : P × range u.lift := (i.1,⟨u.lift i.2,mem_range_self _⟩)
  have hr : Continuous R :=
    continuous_fst.prodMk ((u.lift.continuous.comp continuous_snd).subtype_mk _)
  refine ⟨⟨fun i => U (R i),U.continuous.comp hr⟩,fun i => ?_⟩
  rw [← u.target]
  exact hU (R i)

end SingleControl.Injection
