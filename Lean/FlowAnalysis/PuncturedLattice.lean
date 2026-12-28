module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Periodization
public import FlowAnalysis.GreenLogarithm

@[expose] public section

/-!
# The actual plane with periodic poles removed

The preimage of a once-punctured square torus under its standard planar covering is the complement
of a translated integer lattice.  This module proves its path
connectedness, openness, and the punctured-neighborhood condition at
each pole.  These are concrete geometric inputs to analytic continuation;
no connectedness of an unspecified kernel domain is assumed.
-/

namespace FlowAnalysis.PuncturedLattice

open Set Filter
open scoped Topology
open Periodization

def poles (L : ℝ) (x : Plane) : Set Plane :=
  Set.range (fun n : Lattice => x + shift L n)

def offPoles (L : ℝ) (x : Plane) : Set Plane := (poles L x)ᶜ

theorem poles_countable (L : ℝ) (x : Plane) : (poles L x).Countable :=
  Set.countable_range _

theorem plane_rank_gt_one : 1 < Module.rank ℝ Plane := by
  norm_num [Plane, rank_prod']

/-- Removing all lifts of a torus pole still leaves a path-connected
plane, by the genuine countable-complement theorem in real dimension two. -/
theorem offPoles_isPathConnected (L : ℝ) (x : Plane) :
    IsPathConnected (offPoles L x) :=
  (poles_countable L x).isPathConnected_compl_of_one_lt_rank plane_rank_gt_one

theorem offPoles_isConnected (L : ℝ) (x : Plane) :
    IsConnected (offPoles L x) := (offPoles_isPathConnected L x).isConnected

theorem offPoles_isPreconnected (L : ℝ) (x : Plane) :
    IsPreconnected (offPoles L x) := (offPoles_isConnected L x).isPreconnected

theorem pole_mem (L : ℝ) (x : Plane) : x ∈ poles L x := by
  exact ⟨0, by simp⟩

theorem not_mem_offPoles_self (L : ℝ) (x : Plane) : x ∉ offPoles L x :=
  fun h => h (pole_mem L x)

theorem int_cast_abs_ge_one {n : ℤ} (hn : n ≠ 0) : 1 ≤ |(n : ℝ)| := by
  have h : n ≤ -1 ∨ 1 ≤ n := by omega
  rcases h with h | h
  · have hr : (n : ℝ) ≤ -1 := by exact_mod_cast h
    linarith [neg_le_abs (n : ℝ)]
  · have hr : 1 ≤ (n : ℝ) := by exact_mod_cast h
    exact hr.trans (le_abs_self _)

/-- In the product maximum norm, every nonzero lattice vector has
length at least the positive period. -/
theorem norm_shift_ge_period {L : ℝ} (hL : 0 < L) {n : Lattice} (hn : n ≠ 0) :
    L ≤ ‖shift L n‖ := by
  have hc : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (Prod.ext h.1 h.2)
  rcases hc with h | h
  · calc
      L = L * 1 := by ring
      _ ≤ L * |(n.1 : ℝ)| := mul_le_mul_of_nonneg_left (int_cast_abs_ge_one h) hL.le
      _ = ‖(shift L n).1‖ := by simp [shift, abs_of_pos hL]
      _ ≤ ‖shift L n‖ := norm_fst_le _
  · calc
      L = L * 1 := by ring
      _ ≤ L * |(n.2 : ℝ)| := mul_le_mul_of_nonneg_left (int_cast_abs_ge_one h) hL.le
      _ = ‖(shift L n).2‖ := by simp [shift, abs_of_pos hL]
      _ ≤ ‖shift L n‖ := norm_snd_le _

theorem mem_offPoles_of_ne_of_dist_lt {L : ℝ} (hL : 0 < L) {x y : Plane}
    (hne : y ≠ x) (hd : dist y x < L) : y ∈ offPoles L x := by
  rintro ⟨n, rfl⟩
  have hn : n ≠ 0 := by
    intro hn
    simp [hn] at hne
  have hb := norm_shift_ge_period hL hn
  have heq : dist (x + shift L n) x = ‖shift L n‖ := by
    simp [dist_eq_norm]
  rw [heq] at hd
  exact (not_lt_of_ge hb) hd

theorem punctured_nhds_mem_offPoles {L : ℝ} (hL : 0 < L) (x : Plane) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ offPoles L x := by
  filter_upwards [self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (s := {x}ᶜ)) (Metric.ball_mem_nhds x hL)] with y hy hball
  exact mem_offPoles_of_ne_of_dist_lt hL hy hball

theorem poles_eq_preimage {L : ℝ} (hL : L ≠ 0) (x : Plane) :
    poles L x =
      (fun y : Plane => ((y.1 - x.1) / L, (y.2 - x.2) / L)) ⁻¹'
        ((Set.range ((↑) : ℤ → ℝ)) ×ˢ (Set.range ((↑) : ℤ → ℝ))) := by
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    constructor
    · exact ⟨n.1, by simp [shift, hL]⟩
    · exact ⟨n.2, by simp [shift, hL]⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a, b), ?_⟩
    apply Prod.ext
    · dsimp [shift]
      have h := (eq_div_iff hL).mp ha
      linarith
    · dsimp [shift]
      have h := (eq_div_iff hL).mp hb
      linarith

theorem poles_isClosed {L : ℝ} (hL : L ≠ 0) (x : Plane) : IsClosed (poles L x) := by
  rw [poles_eq_preimage hL x]
  exact (Int.isClosedEmbedding_coe_real.isClosed_range.prod
    Int.isClosedEmbedding_coe_real.isClosed_range).preimage (by fun_prop)

theorem offPoles_isOpen {L : ℝ} (hL : L ≠ 0) (x : Plane) : IsOpen (offPoles L x) :=
  (poles_isClosed hL x).isOpen_compl

/-- The logarithmic-pole contradiction uses the concrete periodic
domain and its proved geometry.  Analyticity and the actual Green
decomposition remain explicit analytic inputs to this theorem. -/
theorem exists_zero_mean_test_detecting_periodic_kernel
    {L : ℝ} (hL : 0 < L) {O : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty) (hOoff : O ⊆ offPoles L 0)
    {K : Plane → Plane}
    (hK₁ : AnalyticOnNhd ℝ (fun p => (K p).1) (offPoles L 0))
    (hK₂ : AnalyticOnNhd ℝ (fun p => (K p).2) (offPoles L 0))
    {e : Plane} (he : e ≠ 0) {a : ℝ} (ha : a ≠ 0)
    {R : Plane → Plane} (hR : ContinuousAt R (0 : Plane))
    (hmodel : ∀ᶠ p in 𝓝[≠] (0 : Plane),
      K p = a • GreenLogarithm.hessianColumn p e + R p) :
    ∃ φ : Plane → ℝ, ZeroMeanTests.IsTest O φ ∧ (∫ p, φ p) = 0 ∧
      ((∫ p, φ p * (K p).1) ≠ 0 ∨ (∫ p, φ p * (K p).2) ≠ 0) :=
  GreenLogarithm.exists_zero_mean_test_detecting_kernel hO hne hOoff
    (offPoles_isPreconnected L 0) (punctured_nhds_mem_offPoles hL 0)
    hK₁ hK₂ he ha hR hmodel

end FlowAnalysis.PuncturedLattice
