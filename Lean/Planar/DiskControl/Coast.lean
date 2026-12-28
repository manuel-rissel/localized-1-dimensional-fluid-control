module

public import Planar.DiskControl.Translate

/-! # Energy approximation followed by free viscous evolution -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Multiple
open Seed (Advance)
variable {K : Type} [MetricSpace K] [CompactSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : C(K,X Ω)} {ν T b : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- An energy limit at b suffices for strong convergence after any
positive free time. The prescribed force is retained on this interval. -/
theorem coast (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b) (hbt : b < T)
    (hf : MemLp F 2 τ) {U : C(K,X Ω)}
    (hu : project K Ω U ∈ reached (family K ν b y F w)) :
    ∃ V ∈ closure (family K ν T y F w), ∀ k, Advance ν F b T (U k) (V k) := by
  let d := T-b
  have hd : 0 < d := sub_pos.mpr hbt
  obtain ⟨Δ,hΔ,hΔT⟩ := exists_between (sub_lt_self T hb)
  obtain ⟨S,hS⟩ := dom.terminal_values hν (dom.strong_evolution hν) hΔT hf
  have hst := Free.stability_of_curl dom hν hΔT hf
    (Free.half_curl dom hν (dom.strong_evolution hν) hΔT hf hS)
    (Free.short_curl dom hν (dom.strong_evolution hν) (hd.trans hΔ) hΔT hf hS)
  have hδ : d ∈ Ioo (0:ℝ) Δ := ⟨hd,hΔ⟩
  let A : C(Solenoidal Ω,X Ω) := ⟨S d,hst.continuous dom.curl_bijective hδ⟩
  have he (u v : X Ω) : Advance ν F b T u v ↔ A (energy Ω u) = v := by
    unfold Advance
    rw [← show (fun r => F (T-d+r)) = (fun r => F (b+r)) by simp [d]]
    constructor
    · rintro ⟨a,ha⟩
      exact val_injective dom.isOpen ((hS d hδ (energy Ω u) a).trans ha.symm)
    · rintro rfl
      obtain ⟨a⟩ := dom.exists_energy_velocity hd hν _ (val_mem Ω u) _
        (Free.shift_force hf hd.le (hΔ.trans hΔT).le)
      exact ⟨a,hS d hδ (energy Ω u) a⟩
  have ha : Continuous (fun R : C(K,Solenoidal Ω) => A.comp R) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact A.continuous.comp (by exact continuous_eval)
  refine ⟨A.comp (project K Ω U),?_,fun _ => (he _ _).mpr rfl⟩
  refine closure_minimal (s := project K Ω '' family K ν b y F w)
    (t := (fun R : C(K,Solenoidal Ω) => A.comp R) ⁻¹' closure (family K ν T y F w))
    ?_ (isClosed_closure.preimage ha) hu
  rintro _ ⟨R,hr,rfl⟩
  obtain ⟨W,hw,hg⟩ := advance_actual dom hν hb hbt hf hr
  have eq : A.comp (project K Ω R) = W := ContinuousMap.ext fun k => (he _ _).mp (hg k)
  change A.comp _ ∈ closure _
  rw [eq]
  exact subset_closure hw

/-- The final regularizing interval can be arbitrarily short. -/
theorem strong (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y : C(K,X Ω))
    (hdense : ∀ b ∈ Ioo (0:ℝ) T, ∀ U : C(K,X Ω),
      project K Ω U ∈ reached (family K ν b y F w)) :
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
  obtain ⟨W,hw,hg⟩ := coast dom hν hb hbt hf (hdense _ ⟨hb,hbt⟩ U)
  refine ⟨W,hw,?_⟩
  rw [dist_comm]
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro k
  have h := hg k
  unfold Advance at h
  rw [sub_sub_cancel] at h
  obtain ⟨a,he⟩ := h
  have he' := val_injective dom.isOpen ((hS d hdt (energy Ω (U k)) a).trans he.symm)
  rw [dist_eq_norm,← he']
  exact hclose _ (mem_range_self k)

end Planar.Interior.DiskControl
