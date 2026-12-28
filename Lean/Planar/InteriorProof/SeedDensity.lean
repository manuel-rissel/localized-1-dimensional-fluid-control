module

public import Planar.InteriorProof.SeedSchedule
public import Planar.InteriorProof.SeedLeg

/-! # Free smoothing of compact families and the original return inputs -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {K : Type} [MetricSpace K] [CompactSpace K] {w : X Ω}

/-- Density in energy before the last free duration yields density of
the strong-start families in the uniform strong norm. -/
theorem family_dense (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y : X Ω)
    (hgen : ∀ z : X Ω, circulation z = 0 → z ∈ universal w) :
    Dense (family K ν T y F w) := by
  have hd := half_pos hT
  have ht := half_lt_self hT
  obtain ⟨S,hS⟩ := dom.terminal_values hν (dom.strong_evolution hν) ht hf
  have hs := Free.stability_of_curl dom hν ht hf
    (Free.half_curl dom hν (dom.strong_evolution hν) ht hf hS)
    (Free.short_curl dom hν (dom.strong_evolution hν) hd ht hf hS)
  intro U
  rw [← closure_closure]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨d,hdt,hclose⟩ := Boundary.short_uniform (energy Ω) S (T/2) hd
    (hs.short dom.curl_bijective hd ht hf) (range U) (isCompact_range U.continuous) ε hε
  have hb : 0 < T-d := sub_pos.mpr (hdt.2.trans ht)
  have hbt : T-d < T := sub_lt_self T hdt.1
  have hfb := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hbt.le))
  let D := family K ν (T-d) y F w
  let J := ContinuousLinearMap.compLeftContinuous ℝ K (energy Ω)
  have hdense : DenseRange (fun V : D => J V.val) :=
    dense_families dom D (nonempty dom hν hb hfb y w)
      (fun z hz => universal_le hν hb y hfb (hgen z hz))
  let A : C(Solenoidal Ω,X Ω) := ⟨S d,hs.continuous dom.curl_bijective hdt⟩
  have ha : Continuous (fun V : C(K,Solenoidal Ω) => A.comp V) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact A.continuous.comp (by exact continuous_eval)
  refine ⟨A.comp (J U),?_,?_⟩
  · refine closure_minimal (s := range (fun V : D => J V.val))
      (t := (fun V : C(K,Solenoidal Ω) => A.comp V) ⁻¹' closure (family K ν T y F w))
      ?_ (isClosed_closure.preimage ha) (hdense (J U))
    rintro _ ⟨V,rfl⟩
    obtain ⟨W,hw,hg⟩ := advance_actual dom hν hb hbt hf V.property
    have he : A.comp (J V.val) = W := by
      ext1 k
      have h := hg k
      unfold Advance at h
      rw [sub_sub_cancel] at h
      obtain ⟨a,he⟩ := h
      exact val_injective dom.isOpen ((hS d hdt (energy Ω (V.val k)) a).trans he.symm)
    change A.comp (J V.val) ∈ closure (family K ν T y F w)
    rw [he]
    exact subset_closure hw
  · rw [dist_comm]
    apply (ContinuousMap.dist_lt_iff hε).mpr
    intro k
    rw [dist_eq_norm]
    exact hclose _ (mem_range_self k)

/-- The subset produced after a fixed free prefix is strong-dense.
This bypasses any need to choose a continuous parametrization of
arbitrary weak witnesses for the endpoints in `families`. -/
theorem families_dense (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (hν : 0 < ν) (hT : 0 < T) (hx : x ∈ Solenoidal Ω) (hf : MemLp F 2 τ)
    (hgen : ∀ z : X Ω, circulation z = 0 → z ∈ universal w) :
    Dense (families K c ν T x F (val Ω w)) := by
  obtain ⟨z,hz⟩ := dom.free_prefix c hν hT x hx F hf
  have hd := half_pos hT
  have hdT := half_lt_self hT
  have hg := Free.shift_force hf hd.le hdT.le
  have hp := hz.2 (T-T/2) ⟨sub_pos.mpr hdT,sub_le_self _ hd.le⟩
  exact (family_dense dom hν hd hg (z (T-T/2)) hgen).mono (to_families dom hν hd hdT hf hp)


/-- Original return inputs obtained from one common stable direction
space. The compact-family quantifiers are discharged by smoothing,
including for families selected using arbitrary solution witnesses. -/
theorem return_inputs (dom : Domain Ω Γ) (c : Chart Ω Γ)
    {ω : Set Plane} (hsub : ω ⊆ Ω) {z : Plane} {a : ℝ} (ha : 0 < a)
    (hω : ∀ x, Profile.sq (x-z) < (3*a)^2 → x ∈ ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z)
    (R : Returns.Rule (X Ω))
    (hpol : Propagates (Returns.generated R {w}))
    (htr : Nonempty (TraceData (Returns.generated R {w})))
    (hstab : Returns.Stable R (space dom w)) : ReturnInputs c w := by
  obtain ⟨v,hv,hcirc⟩ := Profile.jet dom hsub ha hω
  rw [val_injective dom.isOpen (Lp.ext (hv.trans hw.symm))] at hcirc
  have hloc := (Profile.localized ha hω).trans hsub
  have htest := curl_test_mem dom (Profile.smooth ha z) (Profile.compact ha z)
    hloc (Profile.solenoidal ha z) hw
  have hi := Returns.contains R ({w} : Set (X Ω))
  have hm := moment_form_of_traces dom hpol (Classical.choice htr)
  have hgen := eliminate_moment _ (Returns.closed R {w}) hm
    (fun o _ => ⟨w,hi (mem_singleton w),hcirc,(profile_moment_neg dom ha hloc hw o).ne⟩)
  have hseed := seed_mem dom htest hcirc
  have hle : Returns.generated R {w} ≤ space dom w :=
    Returns.minimal (core dom w).isClosed_topologicalClosure
      (singleton_subset_iff.mpr hseed) hstab
  have hu : ∀ z : X Ω, circulation z = 0 → z ∈ universal w :=
    fun z hz => space_le dom w (hle (hgen z hz))
  refine ⟨R,hpol,htr,?_⟩
  intro ν T hν hT u₀ hx F hf b hb K _ _
  have hb₀ := (half_pos hT).trans hb.1
  have hfb := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2.le))
  have hd := families_dense (K := K) dom c hν hb₀ hx hfb hu
  exact ⟨space dom w,(core dom w).isClosed_topologicalClosure,hseed,hstab,
    fun _ _ _ _ _ => hd _⟩

end Planar.Interior.Seed
