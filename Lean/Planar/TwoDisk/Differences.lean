module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Pair

/-! # The translation argument, differences of translates from a pair of rotations -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments Metric
open FlowAnalysis.PhysicalStress (divergence clm_apply_coordinates)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
variable {u v : Plane → Plane} {f g : Plane → ℝ} {c p z : Plane} {r b ρ R L : ℝ}
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)
open FlowAnalysis.GlobalVectorCalculus (planarCurl_contDiff planarCurl_tsupport_subset)
variable {O B : Set Plane} {a t s : ℝ}

open Passage
open scoped ComplexConjugate Real
variable {q d α β y w : ℂ} {x : Plane}
local notation "τ" => Planar.Rotations.turn

variable {m n : ℂ} {A M C : Plane → Plane} {E : Submodule ℝ (Plane → Plane)}
variable {κ η : ℝ}

theorem Supported.around (h : Supported (disk (χ y) r) v) (hr : 0 < r)
    (d : ℂ) (hα : ‖α‖ = 1) : Supported (disk (χ (τ d α y)) r) (TwoDisk.rotate d α v) := by
  simpa only [pivot_eq,ContinuousLinearEquiv.symm_apply_apply] using h.rotate hr d hα

theorem Supported.half (h : Supported (disk (χ y) r) v) (hr : 0 < r) (hd : r ≤ ‖y-d‖) :
    Separates v d := by
  have ha : ‖(-1:ℂ)‖ = 1 := by simp
  refine ⟨-1,ha,Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  have hx' := (mem_center hr).mp (h.inside hx)
  have hy' := (mem_center hr).mp ((h.around hr d ha).inside hy)
  exact (lt_asymm hy' (Rotations.half_turn_separation hd hx'))

theorem Supported.neg (h : Supported O u) : Supported O (-u) := by simpa using h.smul (-1)

/-- A counter-rotation cancels the vector rotation too. This identity
allows the smallest vortex to have arbitrary shape. -/
theorem counter_rotate (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hi : β*α = 1)
    (he : ∀ x, τ d β (τ q α x) = x + (w-n)) (v : Plane → Plane) :
    rotate d β (rotate q α v) = relocate (χ n) (χ w) v := by
  funext x
  let z := pivot q (conj α) (pivot d (conj β) x)
  have he' : pivot d β (pivot q α z) = x := by
    dsimp [z]
    rw [pivot_inverse' hα,pivot_inverse' hβ]
  have he'' := congrArg (ℭ) he'
  rw [code_pivot,code_pivot,he] at he''
  have hz : z = x+(χ n-χ w) := by
    apply (ℭ).injective
    rw [map_add,map_sub,ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply,← he'']
    abel
  rw [rotate,rotate,spin_spin,hi,spin_one]
  exact congrArg v hz

namespace Setup
variable (h : Setup O m n b R L κ η A M C)
include h

/-- Rotate one already available difference about any admissible centre. -/
theorem step (hr : Rotates O E) (hw : A+M+C ∈ E) (hd : d ∈ allowed m n b)
    (hv : Supported (disk (χ y) (R/8)) v) (hs : Steady v)
    (hl : R/8 ≤ ‖y-d‖) (hu : ‖y-d‖ < 7*(R/8))
    (he : v-C ∈ E) (ha : ‖α‖ = 1) : rotate d α v - C ∈ E := by
  obtain ⟨Y,hY,hYs,hYc,hYe⟩ := h.carrier hr hw hd
  have hρ : 0 < R/8 := by linarith [h.geo.radius]
  have hsub : disk (χ y) (R/8) ⊆ disk (χ d) R := by
    apply subdisk hρ h.geo.radius
    rw [dist_eq_norm,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
    linarith
  have hdiff : Y + -v ∈ E := by
    rw [show Y + -v = (Y-C) - (v-C) by abel]
    exact E.sub_mem hYe he
  have hrot := hr hY hYs h.geo.radius ((h.geo.core hd).trans h.inside) hYc h.rateM
    (hv.neg.mono hsub) hs.neg (hv.half hρ hl).neg hdiff ha
  rw [rotate_neg] at hrot
  rw [show rotate d α v - C = (Y-C) - (Y + -rotate d α v) by abel]
  exact E.sub_mem hYe hrot

theorem translated (hr : Rotates O E) (hw : A+M+C ∈ E)
    (hz : Rotations.Reach (allowed m n b) n (R/8) w) :
    relocate (χ n) (χ w) C - C ∈ E := by
  obtain ⟨q,hq,d,hd,α,β,hα,hβ,hi,he,hl,hu,hmove⟩ := hz
  have hρ : 0 < R/8 := by linarith [h.geo.radius]
  have hx := h.step hr hw hq h.small h.third he.ge (by linarith)
    (by rw [sub_self]; exact E.zero_mem) hα
  have hy := h.step hr hw hd (h.small.around hρ q hα)
    (h.third.rotate h.small.smooth hα q) hl hu hx hβ
  rwa [counter_rotate hα hβ hi hmove] at hy

/-- The translation argument, in the common chart for both domains. -/
theorem seed_translation_differences (hr : Rotates O E) (hw : A+M+C ∈ E) :
    ∃ z : Plane, disk z (4*(R/8)) ⊆ disk (χ 0) L ∧
      Disjoint (tsupport C) (disk z (4*(R/8))) ∧
      ∀ x ∈ disk z (3*(R/8)), relocate (χ n) x C - C ∈ E := by
  obtain ⟨z,hz,hreach⟩ := h.geo.reach
  have hρ : 0 < R/8 := by linarith [h.geo.radius]
  refine ⟨χ z,?_,?_,?_⟩
  · have hD (d : ℂ) (hd : d ∈ allowed m n b) (x : ℂ) (hx : ‖x-d‖ < 8*(R/8)) :
        χ x ∈ disk (χ 0) L := by
      apply h.geo.core hd
      rw [mem_center h.geo.radius,ContinuousLinearEquiv.symm_apply_apply]
      linarith
    intro x hx
    have hh := Rotations.disk_in_chart (Ω := χ ⁻¹' disk (χ 0) L) hD hreach (ℭ x)
      ((mem_center (by positivity)).mp hx)
    change χ (ℭ x) ∈ disk (χ 0) L at hh
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hh
  · apply Disjoint.mono_left h.small.inside
    apply disjoint_disks hρ (by positivity)
    rw [norm_sub_rev,hz]
    linarith
  · intro x hx
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      h.translated hr hw (hreach (ℭ x) ((mem_center (by positivity)).mp hx))

end Setup

end Planar.Interior.TwoDisk
