module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Geometry

/-! # The joint rotation of the two smaller vortices -/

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

/-- A sufficient two-disk configuration with seed support in the open disk of radius R/8.
The first two vortices have angular velocities `κ` and `η` respectively. -/
structure Setup (O : Set Plane) (m n : ℂ) (b R L κ η : ℝ)
    (A M C : Plane → Plane) : Prop where
  geo : Geometry m n b R L
  inside : disk (χ 0) L ⊆ O
  outer : Supported O A
  middle : Supported (disk (χ m) b) M
  small : Supported (disk (χ n) (R/8)) C
  first : Steady A
  second : Steady M
  third : Steady C
  rigid : Core A 0 L κ
  rigidM : Core M m R η
  rate : κ ≠ 0
  rateM : η ≠ 0
  nonzero : C ≠ 0

theorem pivot_zero (α y : ℂ) : pivot 0 α (χ y) = χ (α*y) := by
  rw [pivot_origin,spin_eq,ContinuousLinearEquiv.symm_apply_apply]

theorem Supported.about (hv : Supported (disk (χ y) b) v) (hb : 0 < b) (ha : ‖α‖ = 1) :
    Supported (disk (χ (α*y)) b) (TwoDisk.rotate 0 α v) := by
  rw [← pivot_zero]
  exact hv.rotate hb 0 ha

namespace Setup
variable (h : Setup O m n b R L κ η A M C)
include h

theorem smallB : Supported (disk (χ n) b) C :=
  h.small.mono (subdisk_same (by linarith [h.geo.radius]) (by linarith [h.geo.radius,h.geo.bound]))

theorem middleL : Supported (disk (χ 0) L) M := h.middle.mono (h.geo.inner rfl)
theorem smallL : Supported (disk (χ 0) L) C := h.smallB.mono (h.geo.inner h.geo.orbit)

theorem pair : Supported (disk (χ 0) L) (M+C) := h.middleL.add h.smallL

theorem whole : Supported O (A+M+C) :=
  (h.outer.add (h.middleL.mono h.inside)).add (h.smallL.mono h.inside)

theorem steady_pair : Steady (M+C) := by
  apply h.second.add h.third
  exact ((disjoint_disks h.geo.positive h.geo.positive
    (show b+b ≤ ‖n-m‖ by linarith [h.geo.separation])).mono h.smallB.inside h.middle.inside).symm

theorem separated_pair : Separates (M+C) 0 := by
  obtain ⟨ℓ,hℓ⟩ := h.geo.half
  have hpos (x : Plane) (hx : x ∈ tsupport (M+C)) : 0 < ℓ (ℭ x) := by
    apply (hℓ _ _).2
    rcases tsupport_add M C hx with hx'|hx'
    · exact .inl (mem_closedBall.mpr (by rw [dist_eq_norm]
                                         exact ((mem_center h.geo.positive).mp (h.middle.inside hx')).le))
    · exact .inr (mem_closedBall.mpr (by rw [dist_eq_norm]
                                         exact ((mem_center h.geo.positive).mp (h.smallB.inside hx')).le))
  refine ⟨-1,by simp,Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  have hh := hpos _ (rotate_support hy)
  simp only [code_pivot,map_neg,map_one,Rotations.turn,sub_zero,neg_one_mul,zero_add] at hh
  linarith [hpos _ hx]

/-- The first rotation and the subtraction of the available control. -/
theorem eliminated (hr : Rotates O E) (hw : A+M+C ∈ E) (ha : ‖α‖ = 1) :
    rotate 0 α (M+C) - M - C ∈ E := by
  apply Rotations.eliminate_large E hw
  rw [add_assoc] at hw
  exact hr h.outer h.first h.geo.large h.inside h.rigid h.rate h.pair h.steady_pair
    h.separated_pair hw ha

theorem moved_apart (ha : ‖α‖ = 1) (hm : 2*b < ‖α*m-m‖) (hn : 2*b < ‖α*n-m‖) :
    Disjoint (tsupport (rotate 0 α (M+C))) (tsupport M) := by
  rw [rotate_add]
  apply Disjoint.mono_left (tsupport_add _ _)
  rw [disjoint_union_left]
  have hb := h.geo.positive
  exact ⟨(disjoint_disks hb hb (show b+b ≤ ‖α*m-m‖ by linarith)).mono
      (h.middle.about hb ha).inside h.middle.inside,
    (disjoint_disks hb hb (show b+b ≤ ‖α*n-m‖ by linarith)).mono
      (h.smallB.about hb ha).inside h.middle.inside⟩

theorem moved_core (ha : ‖α‖ = 1) (hm : 2*b < ‖α*m-m‖) :
    Core (rotate 0 α (M+C) - M) (α*m) R η := by
  have hm' := h.rigidM.rotate h.geo.radius 0 ha
  simp only [Rotations.turn,zero_add,sub_zero] at hm'
  apply hm'.congr
  intro x hx
  have hb := h.geo.positive
  have hx' := subdisk_same h.geo.radius h.geo.bound hx
  have hd : b+b ≤ ‖α*m-α*n‖ := by
    rw [← mul_sub,norm_mul,ha,one_mul,norm_sub_rev]
    linarith [h.geo.separation]
  have h₁ : x ∉ tsupport (rotate 0 α C) :=
    fun h' => Set.disjoint_left.mp (disjoint_disks hb hb hd) hx' ((h.smallB.about hb ha).inside h')
  have h₂ : x ∉ tsupport M := fun h' =>
    Set.disjoint_left.mp (disjoint_disks hb hb (show b+b ≤ ‖α*m-m‖ by linarith)) hx'
      (h.middle.inside h')
  rw [rotate_add,Pi.sub_apply,Pi.add_apply,image_eq_zero_of_notMem_tsupport h₁,
    image_eq_zero_of_notMem_tsupport h₂,add_zero,sub_zero]

/-- The rotated difference together with all the properties needed for the next
rotation. Neither `Y` nor `C` is required to belong to the subspace. -/
theorem carrier (hr : Rotates O E) (hw : A+M+C ∈ E) (hd : d ∈ allowed m n b) :
    ∃ Y : Plane → Plane, Supported O Y ∧ Steady Y ∧ Core Y d R η ∧ Y-C ∈ E := by
  obtain ⟨α,ha,rfl,hm,hn⟩ := hd
  exact ⟨_,(((h.pair.turn h.geo.large ha).sub h.middleL).mono h.inside),
    (h.steady_pair.rotate h.pair.smooth ha 0).sub h.second (h.moved_apart ha hm hn),
    h.moved_core ha hm,h.eliminated hr hw ha⟩

end Setup

end Planar.Interior.TwoDisk
