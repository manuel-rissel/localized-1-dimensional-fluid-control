module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Approximation.Explicit
public import Planar.Multiple.Endpoint
public import Planar.TwoDisk.Bounded

/-! # Compact families and Proposition 3.3 for finite interior controls -/

@[expose] public noncomputable section
namespace Planar.Approximation.Bounded
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData Planar.FreeControl Planar.Interior
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {F : ℝ → H Ω} {x : Solenoidal Ω} {ι : Type} [Fintype ι] {w : ι → X Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1500000

/-- The elapsed-clock families for (4.1) give (3.5) with a shared
window, the original force and any finite number of profiles. -/
theorem hypothesis_of_multiple (c : Wall dom)
    (hu : ∀ z : X Ω, circulation z = 0 → z ∈ Multiple.universal w)
    (hν : 0 < ν) (hf : MemLp F 2 τ) :
    Hypothesis (Profiles.interior c (fun i => val Ω (w i))) ν T x F := by
  intro b hb γ hγ K hK
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  let a := b/2
  have ha : 0 < a := half_pos hb.1
  have hab : a < b := half_lt_self hb.1
  have hd := sub_pos.mpr hab
  have hf₀ := hf.mono_measure (Measure.restrict_mono_set _
    (Icc_subset_Icc_right (hab.trans hb.2).le))
  obtain ⟨e⟩ := dom.exists_energy_velocity ha hν x.val x.property F hf₀
  let y := strongValue Ω (e.U a)
  have hy : val Ω y = e.U a := e.strong_value dom (dom.strong_evolution hν)
    hf₀ a ⟨ha,le_rfl⟩
  have hj := shift hf ha.le hb.2.le
  let V : C(K,X Ω) := ⟨fun p => reconstruction dom.curl_bijective p.val.val,
    (reconstruction dom.curl_bijective).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp (val Ω).uniformContinuous γ hγ
  obtain ⟨U,hU,hdist⟩ := (Multiple.family_dense (K := K) dom hν hd hj (ContinuousMap.const K y) hu).exists_dist_lt V hδ
  obtain ⟨α,hα,hs⟩ := hU
  let β := fun (p : K) (i : ι) (t : ℝ) => α p i (t-a)
  have hβ : SignalsOn T a b β := by
    have h (i : ι) := delayed_signals (hα i) T
    exact ⟨fun p i => (h i).smooth p (),fun p i => (h i).support p (),
      fun i => (h i).continuous ()⟩
  refine ⟨a,⟨ha,hab⟩,β,hβ,fun p => ⟨val Ω (U p),?_,?_⟩⟩
  · obtain ⟨d,hd'⟩ := hs p
    have hF := Multiple.drive_mem (hα.pulses p) hj w
    obtain ⟨r⟩ := dom.strong_evolution hν _ hd y _ hF d
    have hr := of_curl_path dom hd.le r
    have he : (fun t => F (a+t)) +
        volumeLoad (fun i => val Ω (w i)) a (β p) =
        Multiple.drive (fun t => F (a+t)) w (α p) := by
      funext t
      simp [volumeLoad,Multiple.drive,β]
    have hn : wallLoad (0 : ι → Plane → ℝ) a (β p) = 0 := by
      funext t z
      simp [wallLoad]
    refine ⟨e,y,hy.symm,r.z,r.G,fun t => dom.tangent (r.z t),?_,?_,?_⟩
    · simp only [Profiles.interior,he,hn]
      exact hr
    · change dom.tangent (r.z 0) = _
      rw [show r.z 0 = curl Ω y from hr.initial,Domain.tangent,reconstruction_curl]
    · exact (tail_identity c hν hd hF y hr d).trans hd'.symm
  · rw [dist_comm] at hdist
    rw [← dist_eq_norm]
    exact hclose ((ContinuousMap.dist_lt_iff hδ).mp hdist p)


/-- The controls are shifted into the prescribed final interval after
applying Proposition 3.3 on the shortened clock. -/
theorem multiple_via_3_3 (dom : Domain Ω Γ) (chart : Chart Ω Γ)
    (hu : ∀ z : X Ω, circulation z = 0 → z ∈ Multiple.universal w) :
    Multiple.Controls chart w := by
  intro ν T Δ hν hd ht x hx F hf k L v ε hε
  obtain ⟨c⟩ := wall_exists dom
  obtain ⟨U,hU⟩ := dom.free_prefix chart hν (hd.trans ht) x hx F hf
  have hp := hU.2 (T-Δ) ⟨sub_pos.mpr ht,sub_le_self _ hd.le⟩
  let y := U (T-Δ)
  let G := fun t => F (T-Δ+t)
  have hg : MemLp G 2 (volume.restrict (Icc 0 Δ)) := Free.shift_force hf hd.le ht.le
  let z : Solenoidal Ω := ⟨val Ω y,val_mem Ω _⟩
  have hh := hypothesis_of_multiple (x := z) c hu hν hg
  obtain ⟨t,⟨a,ha,α,hα,hs,hr⟩,he,hL⟩ := proposition_3_3 hν hd hg hh L v ε hε
  have hα' : ∀ i, Pulse Δ (α i) := fun i => ⟨(hα i).1,(hα i).2.1,(hα i).2.2⟩
  obtain ⟨e⟩ := dom.exists_energy_velocity hd hν z.val z.property _
    (Multiple.drive_mem hα' hg w)
  have ht' := (interior_run_iff (x := z) (W := fun i => val Ω (w i))
    c hν hg ha (fun i => (hα i).1) hs e _).mp hr
  have hm : t ∈ Multiple.strongSet ν Δ y G w := ⟨α,hα',e,ht'.symm⟩
  obtain ⟨β,hβ,h⟩ := Multiple.restore_clock dom hν hd ht hf hp hm
  exact ⟨β,hβ,t,h,he,hL⟩

open Planar.Interior.WallEvolution

/-- Theorem 4.2 for bounded domains, with the endpoint argument routed through (3.5). -/
theorem bounded_control_via_3_3 (dom : Domain Ω Γ) (chart : Chart Ω Γ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω)
    (hs : LocallySaturating dom (range w)) : Multiple.Controls chart w := by
  apply multiple_via_3_3 dom chart
  rw [DiskControl.every_direction dom (obstruction hw hs)]
  exact fun _ _ => Submodule.mem_top

open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff planarCurl_tsupport_subset)

/-- The bounded-domain two-disk criterion. Use just its field and
saturation, then apply Theorem 4.2 for bounded domains through Proposition 3.3. -/
theorem two_disk_via_3_3 {O : Set Plane} {m n : ℂ} {b R D κ η : ℝ}
    {A M C : Plane → Plane} (dom : Domain Ω Γ) (hi : O ⊆ Ω)
    (h : TwoDisk.Setup O m n b R D κ η A M C) :
    ∃ u : X Ω, ⇑(val Ω u) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (A+M+C) ∧
      LocallySaturating dom {u} ∧ ∀ chart : Chart Ω Γ,
        Multiple.Controls chart (fun _ : Unit => u) := by
  obtain ⟨u,hu,hs,_⟩ := TwoDisk.bounded_two_disk_control dom hi h
  have hp := (h.mono hi).whole
  obtain ⟨v,hv,hcurl⟩ := hp.jet dom
  have he : v = u := val_injective dom.isOpen (Lp.ext (hv.trans hu.symm))
  subst v
  have ht := (planarCurl_tsupport_subset _).trans hp.inside
  have hw : curl Ω u ∈ TestSpace Ω :=
    ⟨planarCurl (A+M+C),planarCurl_contDiff hp.smooth,Passage.compact_of_inside dom ht,
      ht,hcurl.symm⟩
  refine ⟨u,hu,hs,fun chart => bounded_control_via_3_3 dom chart (fun _ => hw) ?_⟩
  rwa [range_const]

end Planar.Approximation.Bounded
