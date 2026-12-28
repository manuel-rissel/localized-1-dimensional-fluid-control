module

public import Planar.Multiple.Universal
public import Planar.InteriorProof.SeedDensity

/-! # Uniform density after a final uncontrolled interval -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : C(K,X Ω)} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Seed (Advance)
variable [CompactSpace K]

/-- Density in energy before the last free duration yields density of
the strong-start families in the uniform strong norm. -/
theorem family_dense (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y : C(K,X Ω))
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

end Planar.Interior.Multiple
