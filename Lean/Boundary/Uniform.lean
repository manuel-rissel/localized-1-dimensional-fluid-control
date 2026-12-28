module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform approximation on the finite-dimensional observation ball

Pointwise convergence is needed only at the origin and on a fixed basis.
Applying the coordinate expansion in the space of continuous functions on
the ball gives the uniform conclusion without a bound on the operators.
-/

@[expose] public section
noncomputable section
namespace Boundary

open Metric Filter
open scoped Topology

/-- Uniformity in the affine target parameters in the terminal pairing. -/
theorem uniform_affine {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (u : ℕ → E →ᵃ[ℝ] H) (v : E →ᵃ[ℝ] H)
    (h : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (r ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : E) r, ‖u n x - v x‖ < ε := by
  let b := Module.finBasis ℝ E
  let B := closedBall (0 : E) r
  let term (k : Fin (Module.finrank ℝ E)) (a : H) : C(B, H) :=
    ⟨fun p => b.coord k p • a,
      ((b.coord k).continuous_of_finiteDimensional.comp continuous_subtype_val).smul
        continuous_const⟩
  have hc (k : Fin (Module.finrank ℝ E)) : Continuous (term k) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((b.coord k).continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp continuous_snd)).smul continuous_fst
  let expand (f : E →ᵃ[ℝ] H) : C(B, H) :=
    (∑ k, term k (f (b k) - f 0)) + ContinuousMap.const B (f 0)
  have he (f : E →ᵃ[ℝ] H) (p : B) : expand f p = f p := by
    have hd (k : Fin (Module.finrank ℝ E)) :
        f (b k) - f 0 = f.linear (b k) := by
      simpa only [vsub_eq_sub, sub_zero] using (f.linearMap_vsub (b k) 0).symm
    simp only [expand, ContinuousMap.add_apply, ContinuousMap.sum_apply, term,
      ContinuousMap.const_apply, ContinuousMap.coe_mk, hd, Module.Basis.coord_apply]
    have hs := congrArg f.linear (b.sum_repr (p : E))
    rw [map_sum] at hs
    simp only [map_smul] at hs
    rw [hs]
    exact (congrFun f.decomp (p : E)).symm
  have hconst : Continuous (ContinuousMap.const B (β := H)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst
  have ht : Tendsto (fun n => expand (u n)) atTop (𝓝 (expand v)) := by
    unfold expand
    apply Tendsto.add
    · apply tendsto_finsetSum
      intro k _
      exact ((hc k).tendsto _).comp ((h (b k)).sub (h 0))
    · exact (hconst.tendsto _).comp (h 0)
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  intro x hx
  have hp := (ContinuousMap.dist_lt_iff hε).mp hn (⟨x, hx⟩ : B)
  rw [he, he, dist_eq_norm] at hp
  exact hp

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Joint continuity at zero on strong data supplies a single free duration
for every member of a compact target family. Values for negative durations
are extended by the identity. No continuity at zero on rough data is used. -/
theorem short_uniform (j : X →L[ℝ] H) (free : ℝ → H → X) (Δ : ℝ) (hΔ : 0 < Δ)
    (hc : ∀ x : X, ContinuousAt
      (fun p : ℝ × X => if p.1 ≤ 0 then p.2 else free p.1 (j p.2)) (0, x)) :
    ∀ K : Set X, IsCompact K → ∀ η : ℝ, 0 < η →
      ∃ τ ∈ Set.Ioo 0 Δ, ∀ y ∈ K, ‖free τ (j y) - y‖ < η := by
  intro K hK η hη
  let F (p : ℝ × X) := if p.1 ≤ 0 then p.2 else free p.1 (j p.2)
  let good := {p : ℝ × X | ‖F p - p.2‖ < η}
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior good := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    change t = 0 at ht
    subst t
    rw [mem_interior_iff_mem_nhds]
    have h : ContinuousAt (fun p : ℝ × X => ‖F p - p.2‖) (0, x) :=
      ((hc x).sub continuousAt_snd).norm
    exact h (gt_mem_nhds (by simpa [F] using hη : ‖F (0, x) - x‖ < η))
  obtain ⟨U, V, ho, _, hu, hv, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp ho 0 (hu rfl)
  obtain ⟨τ, hτ, hlt⟩ := exists_between (lt_min hΔ hδ)
  have hmem : τ ∈ U := hd (by simpa [mem_ball, Real.dist_eq, abs_of_pos hτ]
    using (lt_min_iff.mp hlt).2)
  refine ⟨τ, ⟨hτ, (lt_min_iff.mp hlt).1⟩, fun y hy => ?_⟩
  have h : (τ, y) ∈ good := interior_subset (hprod ⟨hmem, hv hy⟩)
  simpa [good, F, not_le.mpr hτ] using h

omit [NormedSpace ℝ X] in
/-- The closure assertion corresponding to arbitrarily accurate endpoints. -/
theorem full_closure {A : Set X}
    (h : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ y ∈ A, ‖y - x‖ < ε) :
    closure A = Set.univ := by
  refine Set.eq_univ_of_forall (fun x => Metric.mem_closure_iff.mpr ?_)
  intro ε hε
  obtain ⟨y, hy, hclose⟩ := h x ε hε
  exact ⟨y, hy, by rwa [dist_comm, dist_eq_norm]⟩

end Boundary
