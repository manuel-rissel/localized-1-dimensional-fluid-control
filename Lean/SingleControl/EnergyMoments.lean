module
public import SingleControl.EnergyPath

/-!
# Local convection and the linear annihilators

The pullback of a closed return space to the order-one topology retains
every local convection. Its annihilators are combinations of circulation
and, on a disk, angular momentum.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample Shifts
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 1200000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {kind : Forcing}
  {W : Set (X Ω)} {o : Plane} {v : X Ω}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V}

open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff planarCurl_tsupport_subset)
open FlowAnalysis.Separation (mem_iff_all_annihilators_vanish)

/-- Local saturation for a subspace of either velocity space. -/
def Local (j : X Ω →L[ℝ] V) (E : Submodule ℝ V) : Prop :=
  ∃ z r, 0 < r ∧ closure (disk z r) ⊆ Ω ∧
    LocalConvections (E.comap j.toLinearMap) (disk z r)

/-- The order-one condition coming from a possible angular obstruction. -/
def Balanced (W : Set (X Ω)) (v : X Ω) : Prop :=
  ∀ o, diskAt Ω o → (∀ w ∈ W, moment o w = 0) → moment o v = 0

/-- This is the moment argument in Section 6 applied to the pullback. -/
theorem moments (hc : IsClosed (E : Set V)) (hs : Stable dom j kind E) (hl : Local j E) :
    MomentForm (E.comap j.toLinearMap) := by
  obtain ⟨z,r,hr,hi,h⟩ := hl
  have hc' : IsClosed ((E.comap j.toLinearMap : Submodule ℝ (X Ω)) : Set (X Ω)) :=
    hc.preimage j.continuous
  have he := constant_stable hs.pull
  have ho := disk_open z r
  have hn := disk_nonempty z hr
  have hsub := subset_closure.trans hi
  have hlocal := localCurls_of_convections dom ho (disk_preconnected z r) hn hsub hc'
    (h.patch le_rfl)
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  obtain ⟨hh,⟨d⟩⟩ := Tests.classification ho hsub hn hlocal
    (Tests.traceRich dom ho hn hsub hG) hG.flux (Tests.allValues dom ho hsub hn)
    (constant_paths dom _).paths hc' he
  exact moment_form_of_traces dom hh d

theorem lower_bound (he : admissible dom j kind W E) (hl : Local j E)
    (hw : ∀ w ∈ W, circulation w = 0) (hc : circulation v = 0) (hb : Balanced W v) :
    j v ∈ E := by
  change v ∈ E.comap j.toLinearMap
  apply (mem_iff_all_annihilators_vanish _ (he.2.1.preimage j.continuous) v).mpr
  intro f hf
  rcases moments he.2.1 he.2.2 hl f hf with ⟨d,hd⟩ | ⟨o,ho,d,e,hd⟩
  · rw [hd,hc,mul_zero]
  rw [hd,hc,mul_zero,zero_add]
  by_cases he' : e = 0
  · rw [he',zero_mul]
  apply mul_eq_zero_of_right
  apply hb o ho
  intro w hw'
  have h := hf w (he.1 w hw')
  rw [hd,hw w hw',mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left he'

/-- Every projected self-interaction of a smooth interior velocity has
zero circulation and zero angular moment on every disk domain. -/
theorem local_of_lower_bound (dom : Domain Ω Γ)
    (h : ∀ v, circulation v = 0 → (∀ o, diskAt Ω o → moment o v = 0) → j v ∈ E) :
    Local j E := by
  obtain ⟨z,a,ha,hD⟩ := Profile.choose_disk dom.isOpen dom.nonempty
  have hi : closure (disk z a) ⊆ Ω :=
    (TwoDisk.closure_disk_small ha (show a < 3*a by linarith)).trans (fun x hx => hD x hx)
  refine ⟨z,a,ha,hi,?_⟩
  intro u hu hk hs hd
  have hU : TwoDisk.Supported Ω u := ⟨hu,hk,hs.trans (subset_closure.trans hi),hd⟩
  obtain ⟨U,hvalid,hvel,hcurl⟩ := hU.realize dom
  have he : curl Ω (convection dom U) = selfAdvection U :=
    curl_reconstruction dom.curl_bijective _
  refine ⟨convection dom U,h _ ?_ ?_,?_⟩
  · rw [← mass_identity dom,observe,ContinuousLinearMap.comp_apply,he]
    exact test_self (fun x _ => mass_eq x) hvalid
  · rintro o ⟨R,_,hR⟩
    rw [← inertia_identity dom,observe,ContinuousLinearMap.comp_apply,he]
    exact test_self (angular_wall hR) hvalid
  · rw [he]
    exact advection_ae hvalid (planarCurl_contDiff hu)
      ((planarCurl_tsupport_subset _).trans hU.inside) hcurl hvel

/-- All returns, even with time-dependent forcing, conserve circulation. -/
theorem zero_circulation (hw : ∀ w ∈ W, circulation w = 0)
    (hv : v ∈ space dom (identity Ω) kind W) : circulation v = 0 := by
  have hm : admissible dom (identity Ω) kind W (observe dom mass).ker :=
    ⟨fun w h => (mass_identity dom w).trans (hw w h),(observe dom mass).isClosed_ker,
      invariant_kernel _ _ _ _ (fun _ _ h _ hs =>
        path_invariant (fun x _ => mass_eq x) h hs)⟩
  exact (mass_identity dom v).symm.trans (minimal hm hv)

theorem balanced (hv : v ∈ space dom (identity Ω) kind W) : Balanced W v := by
  rintro o ⟨R,_,hR⟩ hw
  have hm : admissible dom (identity Ω) kind W (observe dom (inertia o)).ker :=
    ⟨fun w h => (inertia_identity dom o w).trans (hw w h),(observe dom _).isClosed_ker,
      invariant_kernel _ _ _ _ (fun _ _ h _ hs => path_invariant (angular_wall hR) h hs)⟩
  exact (inertia_identity dom o v).symm.trans (minimal hm hv)

/-- The bounded order-one entries of Theorem 4.2, for each forcing rule. -/
theorem table_one (dom : Domain Ω Γ) (kind : Forcing) (hw : ∀ w ∈ W, circulation w = 0) :
    Local (identity Ω) (space dom (identity Ω) kind W) ↔
    ∀ v, v ∈ space dom (identity Ω) kind W ↔ circulation v = 0 ∧ Balanced W v := by
  constructor
  · intro hl v
    exact ⟨fun hv => ⟨zero_circulation hw hv,balanced hv⟩,
      fun h => lower_bound (admissible_space dom _ _ W) hl hw h.1 h.2⟩
  · intro hm
    exact local_of_lower_bound dom (fun v hc hv => (hm v).mpr ⟨hc,fun o ho _ => hv o ho⟩)

theorem constant_local (dom : Domain Ω Γ) (W : Set (X Ω)) :
    Local (identity Ω) (space dom (identity Ω) .constant W) ↔ LocallySaturating dom W := by
  rw [constant_one]
  rfl

end SingleControl.Energy
