module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GreenKernelDetection
public import FlowAnalysis.LocalTorusForcing
public import FlowAnalysis.PeriodicVortices

@[expose] public section

/-!
# A nonempty control region separated from any observation modulo the lattice

For an arbitrary observation x, remove the countable set of its lattice
equivalent points from the open planar lift of the quotient control region.
The remaining set is open and nonempty.  The actual Hessian detection
theorem therefore applies uniformly to every observation, whether or not
its quotient lies inside the control region.

The resulting compact smooth vector test has zero component means, its
periodization vanishes at x, and its actual Hessian integral detects the
prescribed nonzero direction.  No projection representation is assumed or
claimed in this module.
-/

noncomputable section

namespace FlowAnalysis.SeparatedControlRegion

open Set MeasureTheory
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing TorusFourier
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenKernelDetection

abbrev Plane := ℝ × ℝ

def separatedRegion (x : Plane) (ω : Set Torus) : Set Plane :=
  toTorus ⁻¹' ω ∩ (fun y : Plane => x - y) ⁻¹' offPoles 1 0

theorem separatedRegion_isOpen (x : Plane) {ω : Set Torus} (hω : IsOpen ω) :
    IsOpen (separatedRegion x ω) :=
  (hω.preimage toTorus_continuous).inter
    ((offPoles_isOpen (by norm_num : (1 : ℝ) ≠ 0) 0).preimage
      (continuous_const.sub continuous_id))

theorem reflected_offPoles_dense (x : Plane) :
    Dense ((fun y : Plane => x - y) ⁻¹' offPoles 1 0) := by
  have hc : ((fun y : Plane => x - y) ⁻¹' poles 1 0).Countable :=
    (poles_countable 1 0).preimage (Homeomorph.subLeft x).injective
  exact hc.dense_compl ℝ

theorem separatedRegion_nonempty (x : Plane) {ω : Set Torus}
    (hω : IsOpen ω) (hne : ω.Nonempty) : (separatedRegion x ω).Nonempty := by
  have hlift : (toTorus ⁻¹' ω).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨y, rfl⟩ := toTorus_surjective q
    exact ⟨y, hq⟩
  exact (reflected_offPoles_dense x).inter_open_nonempty _
    (hω.preimage toTorus_continuous) hlift

theorem separatedRegion_subset_lift (x : Plane) (ω : Set Torus) :
    separatedRegion x ω ⊆ toTorus ⁻¹' ω := inter_subset_left

theorem separatedRegion_avoids_poles (x : Plane) (ω : Set Torus) :
    separatedRegion x ω ⊆ {y | x - y ∈ offPoles 1 0} := inter_subset_right

/-- Every lattice summand is zero at the observation, since a support
point equivalent to x would give a forbidden pole difference. -/
theorem periodizeVector_eq_zero_of_support_avoids_poles (x : Plane) (h : Plane → Plane)
    (hs : tsupport h ⊆ {y | x - y ∈ offPoles 1 0}) :
    periodizeVector 1 h x = 0 := by
  have hz : ∀ n : Lattice, h (x + shift 1 n) = 0 := by
    intro n
    by_contra hn
    have hp := hs (subset_tsupport h hn)
    apply hp
    refine ⟨-n, ?_⟩
    ext <;> simp [shift]
  unfold periodizeVector periodize
  simp only [hz, Prod.fst_zero, Prod.snd_zero, finsum_zero]
  rfl

theorem exists_separated_zero_mean_hessian_test (x : Plane) {ω : Set Torus}
    (hω : IsOpen ω) (hne : ω.Nonempty) {e : Plane} (he : e ≠ 0) :
    ∃ h : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧
      tsupport h ⊆ separatedRegion x ω ∧
      (∫ y, (h y).1) = 0 ∧ (∫ y, (h y).2) = 0 ∧
      Integrable (fun y => hessianColumn potential (x - y) (h y)) ∧
      GreenLogarithm.dot e (∫ y, hessianColumn potential (x - y) (h y)) ≠ 0 :=
  exists_zero_mean_vector_test_hessian_integral x (separatedRegion_isOpen x hω)
    (separatedRegion_nonempty x hω hne) (separatedRegion_avoids_poles x ω) he

/-- A physical localized test for any observation and any nonzero
direction, with all support, mean, and integral properties made explicit. -/
theorem exists_localized_zero_mean_hessian_test (x : Plane) {ω : Set Torus}
    (hω : IsOpen ω) (hne : ω.Nonempty) {e : Plane} (he : e ≠ 0) :
    ∃ h : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧
      tsupport h ⊆ toTorus ⁻¹' ω ∧
      (∀ y ∈ tsupport h, x - y ∈ offPoles 1 0) ∧
      periodizeVector 1 h x = 0 ∧
      (∫ y, (h y).1) = 0 ∧ (∫ y, (h y).2) = 0 ∧
      Integrable (fun y => hessianColumn potential (x - y) (h y)) ∧
      GreenLogarithm.dot e (∫ y, hessianColumn potential (x - y) (h y)) ≠ 0 := by
  obtain ⟨h, hh, hc, hs, hz₁, hz₂, hi, hn⟩ :=
    exists_separated_zero_mean_hessian_test x hω hne he
  have hsep := hs.trans (separatedRegion_avoids_poles x ω)
  exact ⟨h, hh, hc, hs.trans (separatedRegion_subset_lift x ω),
    fun y hy => hsep hy, periodizeVector_eq_zero_of_support_avoids_poles x h hsep,
    hz₁, hz₂, hi, hn⟩

end FlowAnalysis.SeparatedControlRegion
