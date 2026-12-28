module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothFamily

/-!
# Inserting a fixed evolution between two rapid changes

Fix the duration of the middle evolution first. The two approximations
may then use very short positive intervals, depending on that duration.
A final idle control fills the remaining time. This order of choices
avoids any uniform continuity assumption for evolutions at large states.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothFamily

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalEndpointExtension Families
open FamilyPhysical (state freeState)

attribute [local irreducible] TorusSobolev.HasOrder

/-- A nominal middle step with two instantaneous changes gives a genuine
small-time change on every short interval. The middle step must be
continuous at its nominal input and realizable at any translated time. -/
theorem relates_of_word {X : Type*} [PseudoMetricSpace X] (S : Evolution X)
    {x y : X} (hid : S.Relates y y)
    (hword : ∀ ε > 0, ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∀ x', dist x' x < ρ →
      ∃ z w : X, ∃ F : X → X, ContinuousAt F z ∧
        (∀ t u, S.reaches t (t+δ) u (F u)) ∧
        S.Relates x' z ∧ S.Relates (F z) w ∧ dist w y < ε) :
    S.Relates x y := by
  intro ε hε
  obtain ⟨ρ,hρ,hfill⟩ := hid ε hε
  obtain ⟨η,hη,hstep⟩ := hword (ρ/2) (half_pos hρ)
  refine ⟨min ρ η,lt_min hρ hη,?_⟩
  intro a b ha hb hab hlen x' hx'
  have hl := hlen.trans_le (min_le_left _ _)
  have hl' := hlen.trans_le (min_le_right _ _)
  let δ := (b-a)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hab)
  have hδ' : δ < b-a := half_lt_self (sub_pos.mpr hab)
  obtain ⟨z,w,F,hF,hreach,hxz,hzw,hw⟩ :=
    hstep δ hδ (hδ'.trans hl') x' (hx'.trans_le (min_le_right _ _))
  obtain ⟨d,hd,hsecond⟩ := hzw (ρ/2) (half_pos hρ)
  obtain ⟨r,hr,hnear⟩ := Metric.continuousAt_iff.mp hF d hd
  obtain ⟨p,hp,hfirst⟩ := hxz r hr
  obtain ⟨s,hs,hs'⟩ := exists_between
    (lt_min hd (lt_min hp (show 0 < (b-a-δ)/2 by linarith)))
  obtain ⟨hsd,hsp,hsl⟩ := (show s < d ∧ s < p ∧ s < (b-a-δ)/2 by
    simpa only [lt_min_iff] using hs')
  have hend : a+s+δ+s < b := by linarith
  have hmid : a+s < b := by linarith
  obtain ⟨z',hz',he⟩ := hfirst a (a+s) ha (hmid.le.trans hb)
    (by linarith) (by linarith) x' (by simpa using hp)
  obtain ⟨w',hw',he'⟩ := hsecond (a+s+δ) (a+s+δ+s) (by linarith)
    (hend.le.trans hb) (by linarith) (by linarith) (F z') (hnear he)
  have hwy : dist w' y < ρ :=
    (dist_triangle w' w y).trans_lt ((add_lt_add he' hw).trans_eq (add_halves _))
  obtain ⟨y',hy',hfinal⟩ := hfill (a+s+δ+s) b (by linarith) hb hend (by linarith) w' hwy
  exact ⟨y',S.concatenate (S.concatenate (S.concatenate hz' (hreach _ _)) hw') hy',hfinal⟩

/-- The exact free endpoint map on compact families, with its value
identified at every smooth state. -/
theorem free_family (K : Type*) [TopologicalSpace K] [CompactSpace K]
    {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 ≤ δ) (m : ℕ) (g : Fin 2 → SmoothField) :
    ∃ F : C(K,smoothStates m) → C(K,smoothStates m), Continuous F ∧
      (∀ U p, Reach m ν g δ (U p) (F U p)) ∧
      (∀ U p v, v ∈ solenoidalFields → (U p).val = realize m v →
        (F U p).val = realize m ((ConstructedSmoothEvolution.freeData ν hν).curve v δ)) := by
  let D := ConstructedSmoothEvolution.freeData ν hν
  let Ψ := CanonicalFreeEndpoint.endpoint hν D m
  let φ := extend (m : ℝ) Ψ δ
  have hc : Continuous φ :=
    extend_continuous _ Ψ (CanonicalFreeEndpoint.endpoint_continuous hν D m) δ
  have hcomp := extend_compatible D m Ψ (CanonicalFreeEndpoint.endpoint_compatible hν D m)
  have hex : ∀ u : smoothStates m, ∃ w : smoothStates m, w.val = φ u.val ∧ Reach m ν g δ u w := by
    rintro ⟨u,hu⟩
    obtain ⟨v,hv,rfl⟩ := (mem_smoothStates_iff m u).mp hu
    refine ⟨freeState hν m v hv δ,?_,free hν m g hδ v hv⟩
    exact (hcomp δ hδ v hv).symm
  choose w hw hw' using hex
  have hwc : Continuous w := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    exact (hc.comp continuous_subtype_val).congr (fun u => (hw u).symm)
  let e : C(smoothStates m, smoothStates m) := ⟨w,hwc⟩
  refine ⟨fun U => e.comp U,?_,fun U p => hw' (U p),?_⟩
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact e.continuous.comp continuous_eval
  · intro U p v hv hv'
    change (w (U p)).val = _
    rw [hw,hv']
    exact hcomp δ hδ v hv

end ControlFoundations.SmoothFamily
