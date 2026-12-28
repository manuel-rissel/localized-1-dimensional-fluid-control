module
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Restricting a smooth extension to an open neighbourhood

A compact subset of the coordinate image suffices for the transport test.
Multiply the local formula by a smooth cutoff supported in the image.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Filter
open scoped Topology ContDiff

theorem smooth_restriction {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {K U : Set G} {f : G → ℝ}
    (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ p : G → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ tsupport p ⊆ U ∧
      EqOn p f K ∧ (∀ x, f x = 0 → p x = 0) := by
  obtain ⟨V,ho,hv,hc,hvk⟩ := exists_open_between_and_isCompact_closure hk hu hs
  obtain ⟨χ,hχ,_,hχV,hχK⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) ho hk.isClosed hv
  let p := fun x => χ x * f x
  have hsub : Function.support p ⊆ V := by
    rw [← hχV]
    intro x hx hzero
    exact hx (by simp [p,hzero])
  have ht := (closure_mono hsub).trans hc
  refine ⟨p,contDiff_iff_contDiffAt.mpr ?_,HasCompactSupport.of_support_subset_isCompact hvk
    (hsub.trans subset_closure),ht,?_,fun x h => by simp [p,h]⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hu.mem_nhds hx))
    · have hn : x ∉ tsupport p := fun h => hx (ht h)
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hn)
  · intro x hx
    simp [p,(hχK x).mp hx]

end LocalizedBoundary
