module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Momentum

/-! # The two oppositely signed inner vortices -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open Profile (atCentre angular coreCut)
open ControlFoundations.RadialCutoffs (χ_one χ_zero)
open WallEvolution
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "μ" => volume.restrict Ω
variable {a b B R r σ : ℝ} {o x y z : Plane} {O : Set Plane}
  {g : ℝ → ℝ} {u v : Plane → Plane}

open Metric

/-- The radii for the explicit profile with a strictly larger enclosing
disk for the middle field. Its cutoff still ends at a/10. -/
theorem geometry (ha : 0 < a) : Geometry a (Centres.p a) (a/8) (a/20) (2*a) := by
  have hm : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  refine ⟨by positivity,by linarith,(Centres.radius ha).trans hm.symm,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    rw [mem_closedBall,dist_eq_norm] at hx hy
    linarith [norm_sub_le (Centres.p a - x) (a - x),norm_sub_rev (Centres.p a) x,
      norm_sub_rev (a : ℂ) x,show ‖(Centres.p a-x)-(a-x)‖ = a from by
        rw [sub_sub_sub_cancel_right,Centres.distance ha]]
  refine ⟨Complex.reCLM.toLinearMap,?_⟩
  intro x hx
  have aux (c : ℂ) (h : x ∈ closedBall c (a/8)) (hr : ‖c‖ = a) (hc : a/2 ≤ c.re) :
      ‖x‖ < 2*a ∧ 0 < x.re := by
    rw [mem_closedBall,dist_eq_norm] at h
    have hh := Complex.re_le_norm (c-x)
    rw [Complex.sub_re,norm_sub_rev] at hh
    exact ⟨by linarith [norm_le_norm_sub_add x c],by linarith⟩
  rcases hx with h | h
  · exact aux _ h hm (by rw [Complex.ofReal_re]; linarith)
  · exact aux _ h (Centres.radius ha) le_rfl

def outerField (a : ℝ) := atCentre (coreCut (2*a) (5*a/2)) 0
def middleField (a : ℝ) := atCentre (coreCut (a/20) (a/10)) (Profile.c a)
def innerField (σ : ℝ) (x y : Plane) :=
  atCentre (seedCoefficient σ) x - atCentre (seedCoefficient σ) y

structure Placement (a σ : ℝ) (x y : Plane) : Prop where
  positive : 0 < σ
  left : closed x σ ⊆ disk (Profile.p a) (a/160)
  right : closed y σ ⊆ disk (Profile.p a) (a/160)
  apart : Disjoint (closed x σ) (closed y σ)

theorem seed_support (σ : ℝ) (x : Plane) :
    tsupport (atCentre (seedCoefficient σ) x) ⊆ closed x σ :=
  circular_support _ fun _ h => seedCoefficient_zero h

theorem Placement.supported (h : Placement a σ x y) :
    Supported (disk (Profile.p a) (a/160)) (innerField σ x y) :=
  (circular (seedCoefficient_contDiff _) h.positive (fun _ ht => seedCoefficient_zero ht)
    h.left).sub (circular (seedCoefficient_contDiff _) h.positive
      (fun _ ht => seedCoefficient_zero ht) h.right)

theorem Placement.steady (h : Placement a σ x y) : Steady (innerField σ x y) :=
  (seed_steady _ _).sub (seed_steady _ _)
    (h.apart.mono (seed_support _ _) (seed_support _ _))

theorem Placement.nonzero (h : Placement a σ x y) : innerField σ x y ≠ 0 := by
  intro he
  have he' := sub_eq_zero.mp he
  have hd := h.apart.mono (seed_support σ x) (seed_support σ y)
  rw [← he'] at hd
  have hz : atCentre (seedCoefficient σ) x = 0 := by
    funext z
    exact image_eq_zero_of_notMem_tsupport (fun hm => Set.disjoint_left.mp hd hm hm)
  have hs : 0 < σ := h.positive
  have hi := Profile.single_moment x x (seedCoefficient_contDiff σ)
    (seedCoefficient_nonneg _) hs (fun _ ht => seedCoefficient_zero ht)
    (show 0 < σ/2 by positivity) (seedCoefficient_pos (by nlinarith [sq_pos_of_pos hs]))
  rw [hz] at hi
  simpa [angular] using hi.2

theorem Placement.cancel (h : Placement a σ x y) (o : Plane) :
    momentum o (innerField σ x y) = 0 := by
  have h₁ := circular (seedCoefficient_contDiff σ) h.positive (fun _ ht => seedCoefficient_zero ht)
    h.left
  have h₂ := circular (seedCoefficient_contDiff σ) h.positive (fun _ ht => seedCoefficient_zero ht)
    h.right
  rw [innerField,momentum_sub h₁ h₂,radial_momentum h₁,radial_momentum h₂,sub_self]

theorem Placement.setup (h : Placement a σ x y) (ha : 0 < a) :
    Setup (disk 0 (3*a)) a (Centres.p a) (a/8) (a/20) (2*a) 1 1
      (outerField a) (middleField a) (innerField σ x y) := by
  have h₁ : 0 < 2*a := by positivity
  have h₂ : 2*a < 5*a/2 := by linarith
  have h₃ : 0 < a/20 := by positivity
  have h₄ : a/20 < a/10 := by linarith
  refine ⟨geometry ha,?_,?_,?_,?_,?_,?_,h.steady,?_,?_,one_ne_zero,one_ne_zero,h.nonzero⟩
  · rw [map_zero]
    exact subdisk_same h₁ (by linarith)
  · exact circular (Profile.smooth_core h₁ h₂) (h₁.trans h₂) (core_off _ (h₁.trans h₂))
      (closed_inside 0 (h₁.trans h₂) (by linarith))
  · exact circular (Profile.smooth_core h₃ h₄) (h₃.trans h₄) (core_off _ (h₃.trans h₄))
      (closed_inside (Profile.c a) (h₃.trans h₄) (by linarith))
  · rw [show a/20/8 = a/160 by ring]
    exact h.supported
  · exact core_steady h₁ h₂ 0
  · exact core_steady h₃ h₄ (Profile.c a)
  · simpa only [outerField,map_zero] using spin_is_core h₁ h₂ 0
  · exact spin_is_core h₃ h₄ a

end Planar.Interior.AngularExample
