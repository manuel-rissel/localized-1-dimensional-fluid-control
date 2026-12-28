module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedWall.Curls
public import Planar.Approximation.Explicit
public import Planar.Multiple.Endpoint

/-!
# Interior control for fixed data through Proposition 3.3

The translations are tested on the prescribed final time window.
One can also restrict any translation from a larger time interval.
Density on prefixes of that window provides the compact families of
(3.5), with the same body force for each member of each family.
-/

@[expose] public noncomputable section
namespace Planar.Interior.FixedWall
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
open Multiple (Windows family drive Packet)
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {z : X Ω}
set_option maxHeartbeats 1500000

open Planar.WallData Planar.FreeControl Planar.Approximation Planar.Approximation.Bounded
open WallEvolution (LocallySaturating)
variable {dom : Domain Ω Γ} {x : Solenoidal Ω}

/-- Restrict the window of a fixed experiment. -/
theorem translations_shift {l d : ℝ} (hl : 0 ≤ l) (ht : l+d ≤ T) :
    translations ν T F w ≤ translations ν d (fun t => F (l+t)) w := by
  intro v hv a b ha hb hab K _ _ y
  simpa only [add_assoc] using
    translations_le (add_nonneg hl ha) hb (show l+a+b ≤ T by linarith) y hv


/-- All scalar translations imply density for continuous families, in
the uniform strong norm. -/
theorem dense_of_all [CompactSpace K] (B : Set C(K,X Ω)) (hb : B.Nonempty)
    (h : ∀ z : X Ω, z ∈ directions B) : Dense B := by
  classical
  obtain ⟨u,hu⟩ := hb
  intro v
  rw [← closure_closure]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,a,ha⟩ := ControlFoundations.Families.finite_combination_approximation
    (univ : Set (X Ω)) dense_univ (v-u) ε hε
  let f : s → C(K,X Ω) := fun i => a i • ContinuousMap.const K i.val.val
  have add (t : Finset s) : u + ∑ i ∈ t, f i ∈ closure B := by
    induction t using Finset.induction_on with
    | empty => simpa using (show u ∈ closure B from subset_closure hu)
    | @insert i t ht ih =>
      rw [Finset.sum_insert ht,add_comm (f i),← add_assoc]
      exact h i.val.val _ ih (a i)
  refine ⟨_,add Finset.univ,?_⟩
  rw [dist_comm,add_comm,← dist_sub_right (∑ i, f i + u) v u,add_sub_cancel_right]
  exact ha

theorem hypothesis_of_dense (c : Wall dom)
    (hu : ∀ (K : Type) [MetricSpace K] [CompactSpace K], ∀ l d : ℝ,
      0 ≤ l → 0 < d → l+d ≤ T → ∀ y : C(K,X Ω),
        Dense (family K ν d y (fun t => F (l+t)) w))
    (hν : 0 < ν) (hf : MemLp F 2 τ) :
    Hypothesis (Approximation.Bounded.Profiles.interior c (fun i => val Ω (w i))) ν T x F := by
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
  have hj := FreeControl.shift hf ha.le hb.2.le
  let V : C(K,X Ω) := ⟨fun p => reconstruction dom.curl_bijective p.val.val,
    (reconstruction dom.curl_bijective).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp (val Ω).uniformContinuous γ hγ
  obtain ⟨U,hU,hdist⟩ := (hu K a (b-a) ha.le hd
    (by linarith [hb.2]) (ContinuousMap.const K y)).exists_dist_lt V hδ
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
    · simp only [Approximation.Bounded.Profiles.interior,he,hn]
      exact hr
    · change dom.tangent (r.z 0) = _
      rw [show r.z 0 = curl Ω y from hr.initial,Domain.tangent,reconstruction_curl]
    · exact (tail_identity c hν hd hF y hr d).trans hd'.symm
  · rw [dist_comm] at hdist
    rw [← dist_eq_norm]
    exact hclose ((ContinuousMap.dist_lt_iff hδ).mp hdist p)


/-- The elapsed-clock families for (4.1) give (3.5) with a shared
window, the original force and any finite number of profiles. -/
theorem hypothesis_of_moments (c : Wall dom)
    (hu : MomentForm (translations ν T F w))
    (hν : 0 < ν) (hf : MemLp F 2 τ) :
    Hypothesis (Approximation.Bounded.Profiles.interior c (fun i => val Ω (w i))) ν T x F := by
  exact hypothesis_of_dense c (fun _ _ _ _ _ hl hd ht y =>
    family_dense dom hν hf hu hl hd ht y) hν hf

/-- Apply the zero-circulation range theorem to the precise fixed-data space. -/
theorem hypothesis_of_patch (c : Wall dom) (hu : HasPatch dom ν T F w)
    (hν : 0 < ν) (hf : MemLp F 2 τ) :
    Hypothesis (Approximation.Bounded.Profiles.interior c (fun i => val Ω (w i))) ν T x F := by
  have ha := (available_and_curl_range hν hf hu).1
  apply hypothesis_of_dense c _ hν hf
  intro K _ _ l d hl hd ht y
  apply dense_of_all _ (Multiple.nonempty dom hν hd (shift hl hd.le ht hf) y w)
  intro z
  exact translations_le hl hd ht y ((available_iff dom hν hf).mp (ha z))

theorem controls_of_hypothesis (dom : Domain Ω Γ) (chart : Chart Ω Γ)
    (H : ∀ (c : Wall dom) (ν T : ℝ) (F : ℝ → H Ω), 0 < ν → 0 < T →
      MemLp F 2 (volume.restrict (Icc 0 T)) → ∀ x : Solenoidal Ω,
      Hypothesis (Approximation.Bounded.Profiles.interior c (fun i => val Ω (w i))) ν T x F) :
    Multiple.Controls chart w := by
  intro ν T Δ hν hd ht x hx F hf k L v ε hε
  obtain ⟨c⟩ := wall_exists dom
  obtain ⟨U,hU⟩ := dom.free_prefix chart hν (hd.trans ht) x hx F hf
  have hp := hU.2 (T-Δ) ⟨sub_pos.mpr ht,sub_le_self _ hd.le⟩
  let y := U (T-Δ)
  let G := fun t => F (T-Δ+t)
  have hg : MemLp G 2 (volume.restrict (Icc 0 Δ)) := Free.shift_force hf hd.le ht.le
  let z : Solenoidal Ω := ⟨val Ω y,val_mem Ω _⟩
  have hh := H c ν Δ G hν hd hg z
  obtain ⟨t,⟨a,ha,α,hα,hs,hr⟩,he,hL⟩ := proposition_3_3 hν hd hg hh L v ε hε
  have hα' : ∀ i, Pulse Δ (α i) := fun i => ⟨(hα i).1,(hα i).2.1,(hα i).2.2⟩
  obtain ⟨e⟩ := dom.exists_energy_velocity hd hν z.val z.property _
    (Multiple.drive_mem hα' hg w)
  have ht' := (interior_run_iff (x := z) (W := fun i => val Ω (w i))
    c hν hg ha (fun i => (hα i).1) hs e _).mp hr
  have hm : t ∈ Multiple.strongSet ν Δ y G w := ⟨α,hα',e,ht'.symm⟩
  obtain ⟨β,hβ,h⟩ := Multiple.restore_clock dom hν hd ht hf hp hm
  exact ⟨β,hβ,t,h,he,hL⟩

/-- Theorem 4.2 for bounded domains through fixed-data availability, the disk argument
and Proposition 3.3. The only assumptions on the profiles are compact
smooth vorticity and local saturation. -/
theorem bounded_control_of_curl_saturation (dom : Domain Ω Γ) (chart : Chart Ω Γ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω)
    (hs : LocallySaturating dom (range w)) : Multiple.Controls chart w := by
  apply controls_of_hypothesis dom chart
  intro c ν T F hν _ hf x
  exact hypothesis_of_moments c (obstruction dom hν hf hw hs) hν hf

/-- Theorem 4.2 for bounded domains on the paper's compact smooth velocity profiles.
The proof uses the fixed closure of the available increments and the disk case of the zero-circulation range theorem. -/
theorem bounded_control_of_saturation (dom : Domain Ω Γ) (chart : Chart Ω Γ)
    (hw : Profiles w) (hs : LocallySaturating dom (range w)) : Multiple.Controls chart w := by
  apply controls_of_hypothesis dom chart
  intro c ν T F hν _ hf x
  exact hypothesis_of_patch c (hasPatch hν hf hw hs) hν hf

end Planar.Interior.FixedWall
