module

public import SingleControl.Theorems.PrimalWallShift

/-! # Strong translations from the uniform return rule and a final free interval -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Multiple Passage WallEvolution DiskControl
open scoped Topology

variable {Ω Γ : Set Plane} {ι K : Type} [Fintype ι] [MetricSpace K] [CompactSpace K]
  {T ν : ℝ} {F : ℝ → H Ω} {w : ι → X Ω} {v : X Ω}
  {y U : C(K,X Ω)} {kind : Energy.Forcing}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- First fix a positive final gap on which the solution is uncontrolled.
Only the energy accuracy at the beginning of that gap is sent to zero. -/
theorem strong_shift (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hv : v ∈ Energy.space dom (Energy.identity Ω) kind (range w))
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : U ∈ family K ν T y F w) (A : C(K,ℝ)) :
    U + A • ContinuousMap.const K v ∈ closure (family K ν T y F w) := by
  have hd := half_pos hT
  have ht := half_lt_self hT
  obtain ⟨S,hS⟩ := dom.terminal_values hν (dom.strong_evolution hν) ht hf
  have hs := Free.stability_of_curl dom hν ht hf
    (Free.half_curl dom hν (dom.strong_evolution hν) ht hf hS)
    (Free.short_curl dom hν (dom.strong_evolution hν) hd ht hf hS)
  obtain ⟨J,hJ,he⟩ := earlier dom hν hT hf hu
  let B := A • ContinuousMap.const K v
  let C := (fun p : X Ω × X Ω => p.1 + p.2) '' (J ×ˢ range B)
  have hc : IsCompact C :=
    (hJ.prod (isCompact_range B.continuous)).image (continuous_fst.add continuous_snd)
  rw [← closure_closure]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp (he (ε/2) hhalf)
  obtain ⟨d,hd',hclose⟩ := Boundary.short_uniform (energy Ω) S (min r (T/2)) (lt_min hr hd)
    (hs.short dom.curl_bijective hd ht hf) C hc (ε/2) hhalf
  have hdt : d ∈ Ioo 0 (T/2) := ⟨hd'.1,(lt_min_iff.mp hd'.2).2⟩
  have hb : 0 < T-d := sub_pos.mpr (hdt.2.trans ht)
  have hbt : T-d < T := sub_lt_self T hdt.1
  have hbb : T-d ∈ Metric.ball T r ∩ Iio T := by
    rw [mem_inter_iff,Metric.mem_ball,Real.dist_eq,sub_right_comm,sub_self,zero_sub,
      abs_neg,abs_of_pos hdt.1]
    exact ⟨(lt_min_iff.mp hd'.2).1,hbt⟩
  obtain ⟨R,hR,hR',hRU⟩ := hr' hbb
  have hf' := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hbt.le))
  have hreach := energy_shift dom hw hv hν hb hf' hR A
  obtain ⟨W,hw',hg⟩ := coast dom hν hb hbt hf hreach
  refine ⟨W,hw',?_⟩
  rw [dist_comm]
  have he' : dist W (R+B) < ε/2 := by
    apply (ContinuousMap.dist_lt_iff hhalf).mpr
    intro k
    have h := hg k
    unfold Seed.Advance at h
    rw [sub_sub_cancel] at h
    obtain ⟨a,ha⟩ := h
    have he'' := val_injective dom.isOpen ((hS d hdt (energy Ω ((R+B) k)) a).trans ha.symm)
    rw [dist_eq_norm,← he'']
    exact hclose _ ⟨(R k,B k),⟨hR' (mem_range_self k),mem_range_self k⟩,rfl⟩
  refine (dist_triangle W (R+B) (U+B)).trans_lt ?_
  rw [dist_add_right]
  exact (add_lt_add he' hRU).trans_eq (add_halves ε)

theorem strong_directions (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ) (y : C(K,X Ω)) (kind : Energy.Forcing) :
    Energy.space dom (Energy.identity Ω) kind (range w) ≤ directions (family K ν T y F w) := by
  intro v hv U hu A
  exact closure_minimal (s := family K ν T y F w)
    (t := (fun R => R + A • ContinuousMap.const K v) ⁻¹' closure (family K ν T y F w))
    (fun _ h => strong_shift dom hw hv hν hT hf h A)
    (isClosed_closure.preimage (continuous_id.add continuous_const)) hu

end SingleControl.Theorems.PrimalWall
