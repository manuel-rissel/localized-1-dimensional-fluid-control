module

public import Planar.InteriorProof.ImpulseMesh

/-! # A common impulse partition on a compact parameter space -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
variable {K : Type} [MetricSpace K] [CompactSpace K] {ν b T h a c : ℝ}
    {F : ℝ → H Ω} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}

set_option synthInstance.maxHeartbeats 120000

/-- Fix the scale before choosing the mesh. A strict residual bound
on the reference curve allows the auxiliary force to be replaced by
impulses with a single partition for the whole compact family. -/
theorem Curve.schedule (p : Curve Ω K) {D : Data Ω} (hD : D ∈ valid dom)
    (hjump : reconstruction dom.curl_bijective D.1 ∈ E)
    (hν : 0 < ν) (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbT : b ≤ T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hv : ∀ u ∈ Icc b T, ∀ k, p.q (u,k) ∈ valid dom)
    (hA : ∀ u ∈ Icc b T, ∀ k, 2 * ‖h • (p.q (u,k)).2.2.1‖ + 1 < a)
    (hB : ∀ u ∈ Icc b T, ∀ k, ‖h • (drift ν (p.q (u,k)) - (p.r (u,k) - D.1))‖ < c) :
    Schedule ν F E b (p.state dom b) T (p.state dom T) (exponent a h b T) (cost ν h c F b T) := by
  let I := Icc b T ×ˢ (univ : Set K)
  have hi : IsCompact I := isCompact_Icc.prod isCompact_univ
  let Q (x : ℝ × ℝ × K) := p.q x.2 - x.1 • D
  have hQ : Continuous Q := (p.cont.comp continuous_snd).sub (continuous_fst.smul continuous_const)
  have hQ0 (x : ℝ × K) : Q (0,x) = p.q x := by
    change p.q x - (0 : ℝ) • D = _
    rw [zero_smul ℝ D, sub_zero]
  have h₁ : ∀ᶠ d : ℝ in 𝓝 0, ∀ x ∈ I, 2 * ‖h • (Q (d,x)).2.2.1‖ + 1 < a := by
    apply uniform_lt hi (f := fun d x => 2 * ‖h • (Q (d,x)).2.2.1‖ + 1)
    · exact ((continuous_const (y := (2 : ℝ))).mul
        ((continuous_const (y := h)).smul hQ.snd.snd.fst).norm).add (continuous_const (y := (1 : ℝ)))
    · intro x hx
      rw [hQ0]
      exact hA _ hx.1 _
  have h₂ : ∀ᶠ d : ℝ in 𝓝 0, ∀ x ∈ I,
      ‖h • (drift ν (Q (d,x)) - (p.r x - D.1))‖ < c := by
    apply uniform_lt hi (f := fun d x => ‖h • (drift ν (Q (d,x)) - (p.r x - D.1))‖)
    · exact ((continuous_const (y := h)).smul (((drift_continuous ν).comp hQ).sub
        ((p.slope.comp continuous_snd).sub (continuous_const (y := D.1))))).norm
    · intro x hx
      rw [hQ0]
      exact hB _ hx.1 _
  have h₃ : ∀ᶠ d : ℝ in 𝓝 0, d * (a/h) < 1/2 :=
    (continuous_id.mul (continuous_const (y := a/h))).continuousAt.eventually
      (gt_mem_nhds (by change (0:ℝ)*(a/h) < 1/2; norm_num))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and h₃))
  have hd' (d : ℝ) (hd0 : 0 ≤ d) (hdδ : d < δ) := hd (y := d)
    (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg hd0])
  refine subdivide (fun s t => Schedule ν F E s (p.state dom s) t (p.state dom t)
    (exponent a h s t) (cost ν h c F s t)) hbT ?_ ?_ hδ ?_
  · intro t _
    simpa [exponent,cost] using Schedule.start (ν := ν) (F := F) (E := E) t (p.state dom t)
  · intro s hs r hr t ht ps pt
    simpa only [exponent_add, cost_add (hb.trans hs.1) hr.1 ht.1 ht.2 hf] using Passage.append ps pt
  · intro s hs t ht hst
    have hl : ∀ u ∈ Icc 0 (t-s), s+u ∈ Icc b T :=
      fun u hu => ⟨hs.1.trans (le_add_of_nonneg_right hu.1),by linarith [hu.2,ht.2]⟩
    refine p.step hD hjump hν hh ha (hb.trans hs.1) ht.1 ht.2 hf
      (hd' (t-s) (sub_nonneg.mpr ht.1.le) hst).2.2.le
      (fun u hu => hv u (Icc_subset_Icc hs.1 ht.2 hu)) ?_ ?_
    · intro u hu k
      exact ((hd' u hu.1 (hu.2.trans_lt hst)).1 (s+u,k) ⟨hl u hu,mem_univ _⟩).le
    · intro u hu k
      exact ((hd' u hu.1 (hu.2.trans_lt hst)).2.1 (s+u,k) ⟨hl u hu,mem_univ _⟩).le

end Planar.Interior.Passage
