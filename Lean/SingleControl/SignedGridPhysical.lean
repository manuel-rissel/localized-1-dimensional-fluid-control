module
public import SingleControl.SignedGridPlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A physical grid plan for each test function on a smaller interval -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U I : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}


theorem grid_plan_family
    (tube : Tube f A E δ) (fam : Family m q e a band j K τ l Q α b₀ M N)
    (hθ : 0 < v₀.θ) (hL : v₀.θ + c.L < L)
    (hc₀ : IsCompact K₀) (hi : K₀ ⊆ interior K) (hp : tsupport ψ ⊆ B₀.a j '' K₀)
    (hs : ContDiff ℝ ∞ ψ) (prep : Calibration.Preparation b)
    (ht : 0 < τ) (ha : τ < Real.pi) (O : ℝ) :
    ∃ gain lo hi B J, GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O := by
  obtain ⟨lo,hr,hi,hR,B₁,h₁,gain,hg,hg'⟩ :=
    spatial_tiles q e a hθ hL fam.sub fam.compact hc₀ hi hp hs prep ht ha v₀.flux
      fam.floor fam.ceiling fam.reciprocal fam.slopes O
  obtain ⟨B,J,hb⟩ := prep_bounds tube v₀.field.smooth prep h₁.le O
  refine ⟨gain,lo,hi,B,J,hg,hr,hR,hb.nn,hb.decay_nn,fam.one,fam.ap,?_⟩
  filter_upwards [fam.all,eventually_small] with T hwords hT
  obtain ⟨W,G,hG⟩ := hwords
  obtain ⟨D,hD,hd⟩ := calibrated tube dom hb.nn hT.1 (zero_lt_one.trans_le fam.one)
    hg fam.curvature
  refine ⟨W,G,D,hD,?_⟩
  have hδ := (scale_down hg).eventually
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds tube.depth))
  have hs' := (scale_down hg).eventually
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (pow_pos hT.1 2)))
  filter_upwards [hd,hδ,hs',(scale_down hg).eventually hG,hg' T hT.1]
    with h hcal hsmall hsmall' hep htiles
  obtain ⟨d⟩ := hep
  obtain ⟨source⟩ := make_source tube dom v₀ hb htiles hT hsmall hsmall'.le
  exact ⟨⟨source,d,fun _ hC => hcal d hC⟩⟩

theorem grid_plan
    (tube : Tube f A E δ) (v₀ : Setup f c p φ)
    (a : Aligned f c v₀.θ) (band : Band f (interior A) E δ R)
    (hθ : 0 < v₀.θ) (hL : v₀.θ + c.L < L)
    (q : Window B₀ U u) (e : Persistent dom B₀ F U) (j : Inlet.Fibre p t)
    (hf : ∀ k ∈ F, Probe.permitted p (traces dom p v₀.Y₀) k)
    (ht : 0 < τ) (ha : 2*τ < Real.pi) :
    ∃ r s, u ∈ Ioo r s ∧ Ioo r s ⊆ q.levels ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ B₀.a j '' Ioo r s →
    ∀ {b : ℝ → ℝ} (prep : Calibration.Preparation b) (O : ℝ),
      ∃ (m : Cut.OutwardLift p v₀.Y₀) (K : Set ℝ) (α : ℝ) (b₀ : ↥F → ℝ)
        (M N gain lo hi B J : ℝ),
        GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O := by
  obtain ⟨m,L₀,L₁,l,Q,α,b₀,M,N,hu,hfam⟩ := q.family e a band v₀.lift hf j ht ha
  obtain ⟨r,hr,hr'⟩ := exists_between hu.1
  obtain ⟨s,hs,hs'⟩ := exists_between hu.2
  have hi : Icc r s ⊆ interior (Icc L₀ L₁) := by
    rw [interior_Icc]
    exact fun _ hv => ⟨hr.trans_le hv.1,hv.2.trans_lt hs'⟩
  refine ⟨r,s,⟨hr',hs⟩,Ioo_subset_Icc_self.trans
    ((hi.trans interior_subset).trans hfam.sub),?_⟩
  intro ψ hψ hp b prep O
  exact ⟨m,_,α,b₀,M,N,grid_plan_family tube hfam hθ hL isCompact_Icc hi
    (hp.trans (image_mono Ioo_subset_Icc_self)) hψ prep ht (by linarith) O⟩

end SingleControl.Signed
