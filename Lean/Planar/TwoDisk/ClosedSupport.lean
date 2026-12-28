module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Control
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Closed support of the middle vortex with a seed disk of radius R/8

The support of the middle vortex may reach the circle of radius b.
Compactness lets us increase the auxiliary radius while preserving both
geometric conditions. The fields, the rotation cores and the radius R/8
of the seed disk stay fixed.
-/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Shifts
variable {Ω Γ O : Set Plane} {m n : ℂ} {b R L κ η : ℝ}
  {A M C : Plane → Plane}
local notation "χ" => Complex.equivRealProdCLM

/-- The two closed disks have positive clearance from one another and
from the complement of their common open half-disk. -/
theorem Geometry.enlarge (g : Geometry m n b R L) :
    ∃ b' : ℝ, b < b' ∧ Geometry m n b' R L := by
  obtain ⟨ℓ,hℓ⟩ := g.half
  let U := {z : ℂ | ‖z‖ < L ∧ 0 < ℓ z}
  have hu : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const ℓ.continuous_of_finiteDimensional)
  obtain ⟨d,hd,hi⟩ := ((isCompact_closedBall m b).union
    (isCompact_closedBall n b)).exists_cthickening_subset_open hu (show _ ⊆ U from hℓ)
  obtain ⟨e,he,ha⟩ := g.apart.exists_cthickenings (isCompact_closedBall n b) isClosed_closedBall
  rw [cthickening_union,cthickening_closedBall hd.le g.positive.le,
    cthickening_closedBall hd.le g.positive.le] at hi
  rw [cthickening_closedBall he.le g.positive.le,
    cthickening_closedBall he.le g.positive.le] at ha
  let r := min d e + b
  have hr : b < r := lt_add_of_pos_left _ (lt_min hd he)
  have hu' : r ≤ d + b := add_le_add_left (min_le_left _ _) _
  have ha' : r ≤ e + b := add_le_add_left (min_le_right _ _) _
  exact ⟨r,hr,g.radius,g.bound.trans hr.le,g.orbit,
    ha.mono (closedBall_subset_closedBall ha') (closedBall_subset_closedBall ha'),
    ℓ,(union_subset_union (closedBall_subset_closedBall hu')
      (closedBall_subset_closedBall hu')).trans hi⟩

/-- Hypotheses on p. 34 in the planar chart. The middle support uses a
closed disk, while the smallest support uses an open disk. -/
structure ClosedSetup (O : Set Plane) (m n : ℂ) (b R L κ η : ℝ)
    (A M C : Plane → Plane) : Prop where
  geo : Geometry m n b R L
  inside : closure (disk (χ 0) L) ⊆ O
  outer : Supported O A
  middle : Supported {x | Profile.sq (x-χ m) ≤ b^2} M
  small : Supported (disk (χ n) (R/8)) C
  first : Steady A
  second : Steady M
  third : Steady C
  rigid : Core A 0 L κ
  rigidM : Core M m R η
  rate : κ ≠ 0
  rateM : η ≠ 0
  nonzero : C ≠ 0

namespace ClosedSetup
variable (h : ClosedSetup O m n b R L κ η A M C)
include h

theorem toSetup : ∃ b' : ℝ, b < b' ∧ Setup O m n b' R L κ η A M C := by
  obtain ⟨b',hb,hg⟩ := h.geo.enlarge
  refine ⟨b',hb,hg,subset_closure.trans h.inside,h.outer,h.middle.mono ?_,h.small,
    h.first,h.second,h.third,h.rigid,h.rigidM,h.rate,h.rateM,h.nonzero⟩
  intro x hx
  exact lt_of_le_of_lt (show Profile.sq (x-χ m) ≤ b^2 from hx)
    (pow_lt_pow_left₀ hb h.geo.positive.le (by decide))

theorem whole : Supported O (A+M+C) := by
  obtain ⟨_,_,hs⟩ := h.toSetup
  exact hs.whole

theorem scale {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    ClosedSetup O m n b R L (s₁*κ) (s₂*η) (s₁ • A) (s₂ • M) (s₃ • C) := by
  obtain ⟨h₁₂,h₃⟩ := mul_ne_zero_iff.mp hs
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₁₂
  exact ⟨h.geo,h.inside,h.outer.smul _,h.middle.smul _,h.small.smul _,h.first.smul _,
    h.second.smul _,h.third.smul _,h.rigid.smul _,h.rigidM.smul _,mul_ne_zero h₁ h.rate,
    mul_ne_zero h₂ h.rateM,smul_ne_zero h₃ h.nonzero⟩

theorem seed_translation_differences {E : Submodule ℝ (Plane → Plane)} (hr : Rotates O E)
    (hw : A+M+C ∈ E) :
    ∃ z : Plane, disk z (4*(R/8)) ⊆ disk (χ 0) L ∧
      Disjoint (tsupport C) (disk z (4*(R/8))) ∧
      ∀ x ∈ disk z (3*(R/8)), relocate (χ n) x C - C ∈ E := by
  obtain ⟨_,_,hs⟩ := h.toSetup
  exact hs.seed_translation_differences hr hw

end ClosedSetup

open WallEvolution

theorem bounded_two_disk_control_closed (dom : Domain Ω Γ) (hi : O ⊆ Ω)
    (h : ClosedSetup O m n b R L κ η A M C) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (A+M+C) ∧
      LocallySaturating dom {w} ∧ Observes (val Ω w) := by
  obtain ⟨_,_,hs⟩ := h.toSetup
  exact bounded_two_disk_control dom hi hs

theorem bounded_weighted_control_closed (dom : Domain Ω Γ) (hi : O ⊆ Ω)
    (h : ClosedSetup O m n b R L κ η A M C) {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (s₁ • A+s₂ • M+s₃ • C) ∧
      LocallySaturating dom {w} ∧ Observes (val Ω w) :=
  bounded_two_disk_control_closed dom hi (h.scale hs)

end Planar.Interior.TwoDisk

namespace Planar.TorusCriterion
open Planar.Interior Planar.FourierControl ControlFoundations
open PhysicalObservations (representativeField)
variable {O : Set (ℝ × ℝ)} {m n : ℂ} {b R L κ η : ℝ}
  {A M C : (ℝ × ℝ) → (ℝ × ℝ)}

theorem periodic_two_disk_control_closed (ho : Flat O)
    (h : TwoDisk.ClosedSetup O m n b R L κ η A M C) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap h.whole)) ∧
    FiniteControls.Controls (fun _ : Unit => representativeField (wrap h.whole)) := by
  obtain ⟨_,_,hs⟩ := h.toSetup
  exact periodic_two_disk_control ho hs

theorem periodic_weighted_control_closed (ho : Flat O)
    (h : TwoDisk.ClosedSetup O m n b R L κ η A M C)
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap (h.scale hs).whole)) ∧
    FiniteControls.Controls (fun _ : Unit => representativeField (wrap (h.scale hs).whole)) :=
  periodic_two_disk_control_closed ho (h.scale hs)

end Planar.TorusCriterion
