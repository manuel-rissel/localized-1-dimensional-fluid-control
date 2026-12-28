module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Analytic

/-! # The two radii in the mixed interaction argument for arbitrary nonzero compact seeds -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments
variable {f g k H : Plane → ℝ}

/-- A compact nonzero stream function detects all compact tests.
The argument also covers sign changes and zero integral. -/
theorem arbitrary_seed (hi : LocallyIntegrable H volume)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hk : ContDiff ℝ ∞ k) (ht : HasCompactSupport k)
    (hn : k ≠ 0) (hz : paired H g k = 0)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : paired H g f = 0 := by
  obtain ⟨L,hL⟩ : ∃ L : Dual, transform L k ≠ 0 :=
    not_forall.mp fun h => hn (exp_unique hk.continuous ht h)
  have ha := analytic_transform hk.continuous ht L (mem_univ _)
  have he : ∀ᶠ M : Dual in 𝓝 (-L), transform (-M) k ≠ 0 := by
    have ht : Tendsto (fun M : Dual => -M) (𝓝 (-L)) (𝓝 L) := by
      simpa only [neg_neg] using continuous_neg.tendsto (-L)
    exact ht.eventually (ha.continuousAt.eventually_ne hL)
  obtain ⟨hu,hv,_⟩ := paired_transform 0 hi hg hc hf hs
  apply unique_near hu hv (L := -L)
  filter_upwards [he] with M hm
  have h := (paired_transform M hi hg hc hk ht).2.2
  rw [hz,show transform M 0 = 0 by simp [transform],eq_comm] at h
  rw [(paired_transform M hi hg hc hf hs).2.2,(mul_eq_zero.mp h).resolve_right hm,zero_mul]

theorem generate_all (hi : LocallyIntegrable H volume)
    (hk : ContDiff ℝ ∞ k) (ht : HasCompactSupport k) (hn : k ≠ 0)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hall : ∀ z, (∫ x, H x * bracket g (move k z) x) = 0)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, H x * bracket g f x) = 0 := by
  have hz : paired H g k = 0 := funext fun z => (paired_eq hi hg hc hk z).trans (hall z)
  have he := paired_eq hi hg hc hf 0
  simpa only [arbitrary_seed hi hg hc hk ht hn hz hf hs,Pi.zero_apply,sub_zero] using he.symm

variable {r ρ : ℝ} {z : Plane}

/-- Both approximation steps of the mixed interaction argument in dual form, with the
radii in the statement of the paper. -/
theorem local_pairing (hi : LocallyIntegrable H volume) (hr : 0 < r) (hrρ : r < ρ)
    (hk : ContDiff ℝ ∞ k) (ht : HasCompactSupport k) (hn : k ≠ 0)
    (hb : ∀ x ∈ tsupport k, Profile.sq x ≤ r^2)
    (hp : ∀ u ∈ disk z (3*ρ), ∀ v ∈ disk z (3*ρ),
      (∫ x, H x * bracket (move k u) (move k v) x) = 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ disk z (ρ-r))
    (hg : ContDiff ℝ ∞ g) (ht' : HasCompactSupport g) (hs' : tsupport g ⊆ disk z (ρ-r)) :
    (∫ x, H x * bracket f g x) = 0 := by
  let P := fun b : Plane → ℝ => (∫ x, H x * b x) = 0
  refine nested_disks (P := P) hr hrρ hb hk (by simp [P]) hp ?_ f g hf hc hs hg ht' hs'
  intro u hu hc' hall v hv hv'
  exact generate_all hi hk ht hn hu hc' hall hv hv'

theorem local_interaction {E : Submodule ℝ (X Ω)} (dom : Domain Ω Γ)
    (hE : IsClosed (E : Set (X Ω))) (hr : 0 < r) (hrρ : r < ρ)
    (hsub : disk z (ρ-r) ⊆ Ω) (hk : ContDiff ℝ ∞ k) (ht : HasCompactSupport k)
    (hn : k ≠ 0) (hb : ∀ x ∈ tsupport k, Profile.sq x ≤ r^2)
    (hp : pairs E k z ρ) : PatchInteractions E (disk z (ρ-r)) := by
  intro f g hf hc hs hg ht' hs'
  apply hasCurl_of_kills dom hE hf hc (hs.trans hsub) hg
  intro ψ hy
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
  have hi : IntegrableOn (⇑ψ) Ω := (Lp.memLp ψ).integrable (by norm_num)
  exact local_pairing (hi.integrable_indicator dom.isOpen.measurableSet).locallyIntegrable
    hr hrρ hk ht hn hb (fun u hu v hv => kills dom.isOpen hy (hp u hu v hv)) hf hc hs hg ht' hs'

end Planar.Interior.TwoDisk
