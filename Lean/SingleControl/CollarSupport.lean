module

public import SingleControl.CollarRealize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact support and harmonic lifting of periodic collar data
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 600000

open SingleControl.Cone.Rough WavePacket

variable {L δ R r : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {F : Plane → ℝ}
  {s d : ℝ}

def inner (f : Frame L) (r : ℝ) := f.map '' (Icc 0 L ×ˢ Icc (-r) r)

theorem inner_compact (f : Frame L) (r : ℝ) : IsCompact (inner f r) :=
  (isCompact_Icc.prod isCompact_Icc).image (show Differentiable ℝ f.map from f.diff).continuous

theorem inner_shell (f : Frame L) (hr : r < R) : inner f r ⊆ shell f R := by
  rintro _ ⟨⟨s,d⟩,⟨_,hd⟩,rfl⟩
  exact ⟨(s,d),⟨mem_univ _,abs_lt.mp ((abs_le.mpr hd).trans_lt hr)⟩,rfl⟩

theorem chart_mem (f : Frame L) (s : ℝ) (hd : |d| ≤ r) : f.chart s d ∈ inner f r :=
  ⟨(toIcoMod f.length 0 s,d),⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' _ _),abs_le.mp hd⟩,
    reduce_label f _ _⟩

theorem outside (h₀ : ∀ s d, r ≤ |d| → F (s,d) = 0)
    {x : Plane} (hx : x ∉ inner f r) : realize f R F =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [(inner_compact f r).isClosed.isOpen_compl.mem_nhds hx] with y hy
  by_cases h : y ∈ shell f R
  · rw [realize,dite_eq_left h]
    exact h₀ _ _ (le_of_not_gt fun hd => hy (h.choose_spec.2 ▸
      chart_mem f h.choose.1 (show |h.choose.2| ≤ r from hd.le)))
  rw [realize,dite_eq_right h]

structure Cut (R : ℝ) where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  one : ∀ d, |d| ≤ R/4 → χ d = 1
  off : ∀ d, R/2 ≤ |d| → χ d = 0

namespace Band
variable (b : Band f Ω E δ R)
include b

theorem smooth (h : Repeats L F) (hf : ContDiff ℝ ∞ F)
    (h₀ : ∀ s d, R/2 ≤ |d| → F (s,d) = 0) : ContDiff ℝ ∞ (realize f R F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ inner f (R/2)
  · obtain ⟨⟨s,d⟩,⟨_,hd⟩,rfl⟩ := inner_shell f (half_lt_self b.positive) hx
    exact b.realize_at h hf s (abs_lt.mpr hd)
  exact contDiffAt_const.congr_of_eventuallyEq (outside h₀ hx)

theorem core_zero (h₀ : ∀ s d, R/2 ≤ |d| → F (s,d) = 0)
    {x : Plane} (hx : x ∈ E) : realize f R F =ᶠ[𝓝 x] (fun _ => 0) := by
  apply outside h₀
  intro h
  obtain ⟨⟨s,d⟩,⟨_,hd⟩,rfl⟩ := inner_shell f (half_lt_self b.positive) h
  exact b.chart_core (s := s) (abs_lt.mpr hd).le hx

theorem cutoff : Nonempty (Cut R) := by
  obtain ⟨χ,hχ,_⟩ := slow_cutoff (U := Ioo (-(R/2)) (R/2)) (K := Icc (-(R/4)) (R/4))
    isOpen_Ioo isCompact_Icc (fun d hd => abs_lt.mp ((abs_le.mpr hd).trans_lt (by linarith [b.positive])))
  exact ⟨χ,χ.smooth,fun d hd => (hχ d (abs_le.mp hd)).self_of_nhds,
    fun d hd => image_eq_zero_of_notMem_tsupport (fun h => hd.not_gt (abs_lt.mpr (χ.inside h)))⟩

theorem wall : frontier Ω = range f.point := by
  have ho : IsOpen Ω := b.regular ▸ (show IsOpen (interior (closure Ω)) from isOpen_interior)
  rw [← b.tube.wall,frontier,frontier,closure_closure,b.regular,ho.interior_eq]

theorem harmonic_lift (dom : Domain Ω Γ) {p : ℝ → ℝ} (h : Function.Periodic p L)
    (hp : ContDiff ℝ ∞ p) : ∃ g : Switched.Stream, g.Harmonic Ω ∧ ∀ s, g.ψ (f.point s) = p s := by
  obtain ⟨χ⟩ := b.cutoff
  let F : Plane → ℝ := fun z => p z.1 * χ.χ z.2
  have h₁ : Repeats L F := fun d s => by simp only [F,h s]
  have h₂ : ContDiff ℝ ∞ F := (hp.comp contDiff_fst).mul (χ.smooth.comp contDiff_snd)
  have h₃ : ∀ s d, R/2 ≤ |d| → F (s,d) = 0 := fun s d hd => by simp [F,χ.off d hd]
  obtain ⟨g,hg,he⟩ := dom.dirichlet_solver ⟨realize f R F,b.smooth h₁ h₂ h₃⟩
  refine ⟨g,hg,fun s => ?_⟩
  have hw : f.point s ∈ frontier Ω := b.wall.symm ▸ mem_range_self s
  rw [he hw]
  simpa [Frame.chart,F,χ.one 0 (by rw [abs_zero]; linarith [b.positive])] using
    b.realize_chart h₁ s (d := 0) (by simpa using b.positive)

end Band
end SingleControl.CollarWave
