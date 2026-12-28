module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Approximation.Bounded
public import Planar.InteriorWindow

/-! # The explicit interior field (2.1) through Proposition 3.3

Use the jointly smooth coefficient family before the terminal correction
in the proof of Theorem 2.1. Its elapsed time clock is translated to the
original interval. The compact parameter set consists of vorticities.
-/

@[expose] public noncomputable section
namespace Planar.Approximation.Bounded
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData Planar.FreeControl Planar.Interior
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {F : ℝ → H Ω} {x : Solenoidal Ω} {w : X Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1500000

/-- The change of clocks preserves the full smooth topology. -/
theorem delayed_signals {Q : Type} [MetricSpace Q] {a b : ℝ} {α : Q → ℝ → ℝ}
    (h : Seed.Coeff (b-a) α) (T : ℝ) :
    SignalsOn T a b (fun p (_ : Unit) t => α p (t-a)) := by
  have hc (p : Q) : Control b (b-a) (fun t => α p (t-a)) := by
    have hp := Seed.shift_control (h.pulses p) b
    simpa only [sub_sub_cancel] using hp
  refine ⟨fun p _ => (hc p).smooth,fun p _ => ?_,?_⟩
  · have hs := (hc p).support
    rw [sub_sub_cancel] at hs
    exact hs.trans Ioo_subset_Icc_self
  · intro i n
    let g : C(Q × Icc (0:ℝ) T,ℝ) :=
      ⟨fun z => iteratedDeriv n (α z.1) (z.2.val-a),
        (h.derivatives n).comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
    refine ⟨g.curry,fun p t => ?_⟩
    simp only [iteratedDeriv_comp_sub_const]
    rfl

/-- The zero-circulation directions already constructed in the explicit
profile proof give the full continuous-control hypothesis (3.5). -/
theorem hypothesis_of_directions (c : Wall dom)
    (hu : ∀ z : X Ω, circulation z = 0 → z ∈ Seed.universal w)
    (hν : 0 < ν) (hf : MemLp F 2 τ) :
    Hypothesis (Profiles.interior c (fun _ : Unit => val Ω w)) ν T x F := by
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
  obtain ⟨U,hU,hdist⟩ := (Seed.family_dense (K := K) dom hν hd hj y hu).exists_dist_lt V hδ
  obtain ⟨α,hα,hs⟩ := hU
  refine ⟨a,⟨ha,hab⟩,_,delayed_signals hα T,fun p => ⟨val Ω (U p),?_,?_⟩⟩
  · obtain ⟨d,hd'⟩ := hs p
    have hF := load_mem (hα.pulses p) hj (val Ω w)
    obtain ⟨r⟩ := dom.strong_evolution hν _ hd y _ hF d
    have hr := of_curl_path dom hd.le r
    have he : (fun t => F (a+t)) +
        volumeLoad (fun _ : Unit => val Ω w) a (fun _ t => α p (t-a)) =
        load (fun t => F (a+t)) (val Ω w) (α p) := by
      funext t
      simp [volumeLoad,load]
    have hn : wallLoad (0 : Unit → Plane → ℝ) a (fun _ t => α p (t-a)) = 0 := by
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

/-- A second proof of Theorem 2.1 using Proposition 3.3 and the actual
field (2.1), with the same profile chosen before all data. -/
theorem theorem_2_1_via_3_3 : InteriorStatement := by
  intro Ω Γ region dom hsub _ _ z a ha hω chart
  obtain ⟨w,hw,hcirc⟩ := Profile.jet dom hsub ha hω
  have hu := Passage.all_directions dom hsub ha hω hw hcirc
  refine ⟨w,hw,?_⟩
  intro ν T hν hT u₀ hx F hf k L v ε hε
  obtain ⟨c⟩ := wall_exists dom
  have hh := hypothesis_of_directions (x := ⟨u₀,hx⟩) c hu hν hf
  obtain ⟨α,hα,y,hy,he,hL⟩ := proposition_3_3_interior hν hT hf hh L v ε hε chart
  have ht : total F (fun _ : Unit => val Ω w) α = load F (val Ω w) (α ()) := by
    funext t
    simp [total,load]
  rw [ht] at hy
  exact ⟨α (),⟨(hα ()).1,(hα ()).2.1,(hα ()).2.2⟩,y,hy,he,hL⟩

end Planar.Approximation.Bounded
